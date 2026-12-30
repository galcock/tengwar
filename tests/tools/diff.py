"""Every case must print exactly what CPython prints. usage: diff.py [tengwar args...]"""
import subprocess, sys, os, glob, difflib
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
exe = os.environ.get("TENGWAR") or os.path.join(here, "../../target/release/tengwar")
args = [a for a in sys.argv[1:] if not a.endswith(".tw")]
files = [a for a in sys.argv[1:] if a.endswith(".tw")] or sorted(glob.glob(os.path.join(here, "../cases/*.tw")))
def one(f):
    py = subprocess.run([sys.executable, f], capture_output=True, text=True, timeout=30)
    try:
        tw = subprocess.run([exe, *args, f], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        return f, ["timeout"], py
    a, b = py.stdout.splitlines(), tw.stdout.splitlines()
    d = [l for l in difflib.unified_diff(a, b, "python", "tengwar", lineterm="", n=0) if not l.startswith("@@")]
    if tw.stderr.strip() and not py.stderr.strip():
        d += tw.stderr.strip().splitlines()[:12]
    return f, d, py
bad = 0
with ThreadPoolExecutor(6) as ex:
    for f, d, py in ex.map(one, files):
        if py.returncode: print("PYTHON FAILED", os.path.basename(f), py.stderr[-300:])
        if d:
            bad += 1
            print("DIFF", os.path.basename(f)); print("\n".join("  " + x[:300] for x in d[:24]))
print(f"{len(files)-bad}/{len(files)} identical to CPython")
sys.exit(bool(bad))
