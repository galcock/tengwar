// What Rust cannot do safely by itself: jump out of machine code, turn a bad
// memory access into a restart, and expose saved registers to the collector.
#include <setjmp.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>

static sigjmp_buf jb;
static volatile sig_atomic_t active;
static char *alt;

static void on_fault(int sig) {
    if (active) {
        active = 0;
        siglongjmp(jb, 2);
    }
    signal(sig, SIG_DFL);
    raise(sig);
}

// Runs f. 0: finished, otherwise the code given to tw_exit, or 2 for a fault.
int tw_enter(void (*f)(void)) {
    if (!alt) alt = malloc(1 << 16);
    stack_t ss;
    memset(&ss, 0, sizeof ss);
    ss.ss_sp = alt;
    ss.ss_size = 1 << 16;
    sigaltstack(&ss, 0);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fault;
    sa.sa_flags = SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE};
    struct sigaction old[5];
    for (int i = 0; i < 5; i++) sigaction(sigs[i], &sa, &old[i]);
    int r = sigsetjmp(jb, 1);
    if (r == 0) {
        active = 1;
        f();
    }
    active = 0;
    for (int i = 0; i < 5; i++) sigaction(sigs[i], &old[i], 0);
    return r;
}

_Noreturn void tw_exit(int code) {
    active = 0;
    siglongjmp(jb, code);
}

// Calls f with the address below which nothing live is stored.
__attribute__((noinline)) void tw_stack(void (*f)(void *)) {
    void *r[16];
#if defined(__aarch64__)
    __asm__ volatile("stp x19, x20, [%0]\nstp x21, x22, [%0, #16]\nstp x23, x24, [%0, #32]\n"
                     "stp x25, x26, [%0, #48]\nstp x27, x28, [%0, #64]\nstr x29, [%0, #80]" : : "r"(r) : "memory");
#elif defined(__x86_64__)
    __asm__ volatile("movq %%rbx, (%0)\nmovq %%rbp, 8(%0)\nmovq %%r12, 16(%0)\nmovq %%r13, 24(%0)\n"
                     "movq %%r14, 32(%0)\nmovq %%r15, 40(%0)" : : "r"(r) : "memory");
#else
#error "unsupported processor"
#endif
    f(r);
    __asm__ volatile("" : : "r"(r) : "memory");
}
