"""Run HumanEval's reference solutions, unchanged, through Tengwar.
usage: humaneval.py <HumanEval.jsonl.gz> [tengwar args...]"""
import gzip, json, subprocess, sys, os, tempfile, collections
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
exe = os.environ.get("TENGWAR") or os.path.join(here, "../../target/release/tengwar")
rows = [json.loads(l) for l in gzip.open(sys.argv[1])]
args = sys.argv[2:]
tmp = tempfile.mkdtemp()
def one(r):
    src = r["prompt"] + r["canonical_solution"] + "\n" + r["test"] + f"\ncheck({r['entry_point']})\n"
    p = os.path.join(tmp, r["task_id"].replace("/", "_") + ".tw")
    open(p, "w").write(src)
    try:
        o = subprocess.run([exe, *args, p], capture_output=True, text=True, timeout=20)
        return r["task_id"], o.returncode, (o.stderr or o.stdout).strip()
    except subprocess.TimeoutExpired:
        return r["task_id"], 99, "timeout"
with ThreadPoolExecutor(6) as ex:
    res = list(ex.map(one, rows))
bad = [r for r in res if r[1]]
for t, c, e in bad:
    print(t, c, " | ".join(e.splitlines()[-3:])[:260])
print(f"pass {len(res)-len(bad)}/{len(res)}   files in {tmp}")
