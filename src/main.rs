use tengwar::cli;

#[global_allocator]
static A: tengwar::mem::Counting = tengwar::mem::Counting;

fn main() {
    // The server lives long and runs every program in a process of its own.
    if std::env::args().nth(1).as_deref() != Some("mcp") {
        tengwar::mem::reuse();
    }
    let a: Vec<String> = std::env::args().skip(1).collect();
    // Deep recursion in the program needs a deep stack here.
    let r = std::thread::Builder::new().stack_size(1 << 30).spawn(move || cli::main(a)).unwrap().join();
    std::process::exit(r.unwrap_or(101))
}
