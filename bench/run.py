"""Time Tengwar against CPython, Node and Rust. Whole process, best of N, start-up included.
usage: run.py [names...]"""
import glob, os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__))
exe = os.environ.get("TENGWAR") or os.path.join(here, "../target/release/tengwar")
names = sys.argv[1:] or sorted(os.path.basename(f)[:-3] for f in glob.glob(here + "/tw/*.tw"))
def best(cmd, n):
    b, out = 1e9, ""
    for _ in range(n):
        t = time.perf_counter()
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        b = min(b, time.perf_counter() - t)
        out = p.stdout
        if p.returncode: return None, p.stderr[-200:]
    return b * 1000, out
print(f"{'':10}{'Tengwar':>10}{'Python':>10}{'Node':>10}{'Rust':>10}   vs Python  vs Node")
for n in names:
    tw, a = best([exe, "--engine=native", f"{here}/tw/{n}.tw"], 5)
    py, b = best([sys.executable, f"{here}/tw/{n}.tw"], 5)
    js = best(["node", f"{here}/js/{n}.js"], 5)[0] if os.path.exists(f"{here}/js/{n}.js") else None
    rs = None
    if os.path.exists(f"{here}/rs/{n}.rs"):
        o = f"{here}/../target/bench_{n}"
        if not os.path.exists(o): subprocess.run(["rustc", "-O", "-o", o, f"{here}/rs/{n}.rs"], check=True)
        rs = best([o], 5)[0]
    f = lambda v: f"{v:8.1f}ms" if v else f"{'-':>10}"
    note = "" if a == b else "   OUTPUT DIFFERS" if tw else "   " + a.strip()
    print(f"{n:10}{f(tw)}{f(py)}{f(js)}{f(rs)}   " + (f"{py/tw:7.1f}x" if tw and py else "") + (f"{js/tw:8.1f}x" if tw and js else "") + note, flush=True)
