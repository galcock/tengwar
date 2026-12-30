"""Cut a program down to the smallest one that still prints something different from CPython.
usage: shrink.py <file.tw> [tengwar args...]"""
import ast, os, subprocess, sys, tempfile, warnings
warnings.simplefilter('ignore')
here = os.path.dirname(os.path.abspath(__file__))
exe = os.environ.get("TENGWAR") or os.path.join(here, "../../target/release/tengwar")
args = sys.argv[2:] or ["--engine=auto"]
tmp = tempfile.mktemp(suffix=".tw")
def go(c):
    try: r = subprocess.run(c, capture_output=True, text=True, timeout=5); return r.returncode, r.stdout, r.stderr
    except Exception: return None, "", ""
def setty(e):
    return isinstance(e, (ast.Set, ast.SetComp)) or isinstance(e, ast.Call) and getattr(e.func, "id", "") == "set" or isinstance(e, ast.BinOp) and setty(e.left)
def bad(src):
    # The order of a set is not defined, so do not walk one.
    if any(setty(n.iter) for n in ast.walk(ast.parse(src)) if isinstance(n, (ast.For, ast.comprehension))): return False
    open(tmp, "w").write(src)
    a = go([sys.executable, "-W", "ignore", tmp])
    if a[0] is None or "SyntaxError" in a[2] or "NameError" in a[1] + a[2] or "UnboundLocal" in a[1] + a[2] or "TypeError" in a[1] + a[2] or "AttributeError" in a[1] + a[2]: return False
    b = go([exe, *args, tmp])
    if b[0] in (2, 98, 99, None) or '<' in a[1] + b[1]: return False
    return a[1] != b[1] or (a[0] == 0) != (b[0] == 0)
class Sub(ast.NodeTransformer):
    """Replace the n-th expression by option k, or drop the n-th statement."""
    def __init__(s, n, k): s.n, s.k, s.i, s.hit = n, k, 0, False
    def visit(s, node):
        if isinstance(node, (ast.expr, ast.stmt)):
            me = s.i; s.i += 1
            if me == s.n:
                o = []
                if isinstance(node, ast.stmt):
                    o = [ast.Pass()] if not isinstance(node, ast.Pass) else []
                    for f in ("body", "orelse", "finalbody"):
                        v = getattr(node, f, None)
                        if isinstance(v, list) and v and not isinstance(node, (ast.FunctionDef, ast.ClassDef)): o.append(v)
                elif not isinstance(getattr(node, "ctx", None), ast.Store):
                    if not isinstance(node, (ast.Constant, ast.Name)):
                        o = [c for c in ast.iter_child_nodes(node) if isinstance(c, ast.expr)]
                        o += [ast.Constant(1), ast.Constant("a"), ast.List([], ast.Load())]
                if s.k < len(o): s.hit = True; return o[s.k]
                return node
        return s.generic_visit(node)
src = ast.unparse(ast.parse(open(sys.argv[1]).read()))
assert bad(src), "no difference"
again = True
while again:
    again = False; n = 0
    while True:
        k = 0; seen = False
        while k < 7:
            t = ast.parse(src); v = Sub(n, k)
            try: new = ast.unparse(v.visit(t)); compile(new, "x", "exec")
            except Exception: k += 1; continue
            if v.i > n: seen = True
            if v.hit and len(new) < len(src) and bad(new): src = new; again = True; k = 0; continue
            if not v.hit: break
            k += 1
        if not seen: break
        n += 1
print("\n".join(l for l in src.splitlines() if l.strip() != 'pass' or l.startswith(' ')))
a, b = go([sys.executable, "-W", "ignore", tmp]), None
open(tmp, "w").write(src)
a, b = go([sys.executable, "-W", "ignore", tmp]), go([exe, *args, tmp])
print("# python :", repr(a[1][:200]), "\n# tengwar:", repr(b[1][:200]), b[2].strip()[-160:])
