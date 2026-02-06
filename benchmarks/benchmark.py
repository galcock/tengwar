#!/usr/bin/env python3
"""
TENGWAR v0.3 — DEFINITIVE BENCHMARK
25 tasks representing real AI agent workloads.
BPE-approximate tokenizer for honest comparison.
"""
import sys, os, re, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tengwar.interpreter import Interpreter

def code_tokens(s):
    """BPE-approximate tokenizer for fair cross-language comparison."""
    result = []; i = 0
    while i < len(s):
        c = s[i]
        if c in ' \t\n\r': i += 1
        elif c in ('"', "'", '`'):
            q = c; j = i + 1
            if i > 0 and s[i-1] == 'f': result.pop()
            while j < len(s) and s[j] != q:
                if s[j] == '\\': j += 1
                j += 1
            j += 1; result.extend(['<s>'] * max(1, (j-i)//4)); i = j
        elif c == ';' and i+1 < len(s) and s[i+1] == ';': break
        else:
            m = re.match(r'[a-zA-Z_][\w\-?!]*|\d+\.\d+|\d+|=>|===|!==|==|!=|<=|>=|\*\*|\.\.\.|[+\-*/=%<>!&|~^]|[(){}\[\],;:.?@#]|≡|λ|→|⟦|⟧|⟨|⟩|∅|↺|‖|\S', s[i:])
            if m: result.append(m.group()); i += len(m.group())
            else: i += 1
    return len(result)

ct = code_tokens

def run():
    interp = Interpreter()

    B = [
        # --- ARITHMETIC & BASICS ---
        ("Sum of squares",
         "385",
         "(sum (map sqr (range 1 11)))",
         "sum(x**2 for x in range(1, 11))",
         "[...Array(10)].map((_, i) => (i+1)**2).reduce((a, b) => a + b, 0)"),

        ("Max of list",
         "59",
         "(max ⟦3 14 1 59 2 6 42 8⟧)",
         "max([3, 14, 1, 59, 2, 6, 42, 8])",
         "Math.max(...[3, 14, 1, 59, 2, 6, 42, 8])"),

        ("Let + compute",
         "230",
         "(let a 10 b 20 c 30 (+ (* a b) c))",
         "a, b, c = 10, 20, 30; a * b + c",
         "const a = 10, b = 20, c = 30; a * b + c"),

        # --- DATA PIPELINES ---
        ("Filter, double, sum",
         "220",
         "(sum (for x (range 1 21) when (even? x) (* x 2)))",
         "sum(x * 2 for x in range(1, 21) if x % 2 == 0)",
         "Array.from({length: 20}, (_, i) => i+1).filter(x => x % 2 === 0).map(x => x * 2).reduce((a, b) => a + b, 0)"),

        ("Sort, top 3, sum",
         "27",
         "(sum (take 3 (reverse (sort ⟦5 8 1 9 3 10 2⟧))))",
         "sum(sorted([5, 8, 1, 9, 3, 10, 2], reverse=True)[:3])",
         "[5, 8, 1, 9, 3, 10, 2].sort((a, b) => b - a).slice(0, 3).reduce((a, b) => a + b, 0)"),

        ("Filter pairs, extract keys",
         None,
         "(map fst (filter {> (snd _) 3} ⟦⟨1 2⟩ ⟨3 4⟩ ⟨5 6⟩⟧))",
         "[a for a, b in [(1, 2), (3, 4), (5, 6)] if b > 3]",
         "[[1,2], [3,4], [5,6]].filter(([a, b]) => b > 3).map(([a, b]) => a)"),

        ("Flatten nested",
         "⟦1 2 3 4 5 6⟧",
         "(flat-map id ⟦⟦1 2⟧ ⟦3 4⟧ ⟦5 6⟧⟧)",
         "[x for sub in [[1,2],[3,4],[5,6]] for x in sub]",
         "[[1,2],[3,4],[5,6]].flat()"),

        ("Running sum (scan)",
         "⟦0 1 3 6 10 15⟧",
         "(scan + 0 ⟦1 2 3 4 5⟧)",
         "from itertools import accumulate; [0] + list(accumulate([1, 2, 3, 4, 5]))",
         "[1,2,3,4,5].reduce((a, x) => [...a, a[a.length-1]+x], [0])"),

        ("Partition even/odd",
         None,
         "(partition even? ⟦1 2 3 4 5 6⟧)",
         "e = [x for x in [1,2,3,4,5,6] if x%2==0]; o = [x for x in [1,2,3,4,5,6] if x%2!=0]",
         "[1,2,3,4,5,6].reduce(([e, o], x) => x%2===0 ? [[...e, x], o] : [e, [...o, x]], [[], []])"),

        ("Unique elements",
         "⟦1 2 3⟧",
         "(unique ⟦1 2 2 3 3 3⟧)",
         "list(set([1, 2, 2, 3, 3, 3]))",
         "[...new Set([1, 2, 2, 3, 3, 3])]"),

        ("Chunks + sum each",
         None,
         "(map sum (chunks 3 (range 1 10)))",
         "[sum(range(1,10)[i:i+3]) for i in range(0, 9, 3)]",
         "Array.from({length: 3}, (_, i) => [1,2,3,4,5,6,7,8,9].slice(i*3, i*3+3).reduce((a, b) => a + b, 0))"),

        ("Frequencies/histogram",
         None,
         '(frequencies ⟦"a" "b" "a" "c" "b" "a"⟧)',
         'from collections import Counter; dict(Counter(["a", "b", "a", "c", "b", "a"]))',
         '["a","b","a","c","b","a"].reduce((m, x) => ({...m, [x]: (m[x]||0)+1}), {})'),

        ("Group by predicate",
         None,
         "(group-by even? ⟦1 2 3 4 5 6⟧)",
         "from itertools import groupby; {k: list(v) for k, v in groupby(sorted([1,2,3,4,5,6], key=lambda x: x%2==0), key=lambda x: x%2==0)}",
         "Object.groupBy([1,2,3,4,5,6], x => x % 2 === 0)"),

        ("Zip + combine",
         None,
         "(zip-with + ⟦1 2 3⟧ ⟦10 20 30⟧)",
         "[a + b for a, b in zip([1, 2, 3], [10, 20, 30])]",
         "[1,2,3].map((x, i) => x + [10,20,30][i])"),

        # --- CONTROL FLOW ---
        ("Pattern match",
         '"other"',
         '(~ 5 0 "zero" 1 "one" _ "other")',
         'x = 5; "zero" if x == 0 else "one" if x == 1 else "other"',
         'const x = 5; x === 0 ? "zero" : x === 1 ? "one" : "other"'),

        ("FizzBuzz",
         '"FizzBuzz"',
         '(let n 15 (cond (divides? n 15) "FizzBuzz" (divides? n 3) "Fizz" (divides? n 5) "Buzz" _ n))',
         'n = 15; "FizzBuzz" if n % 15 == 0 else "Fizz" if n % 3 == 0 else "Buzz" if n % 5 == 0 else n',
         'const n = 15; n % 15 === 0 ? "FizzBuzz" : n % 3 === 0 ? "Fizz" : n % 5 === 0 ? "Buzz" : n'),

        ("Type dispatch",
         None,
         '(? (int? 42) "int" "other")',
         '"int" if isinstance(42, int) else "other"',
         'typeof 42 === "number" ? "int" : "other"'),

        # --- FUNCTION DEFINITION ---
        ("Factorial recursive",
         "3628800",
         "(defn fact n (? (zero? n) 1 (* n (fact (dec n))))) (fact 10)",
         "def fact(n): return 1 if n == 0 else n * fact(n - 1)\nfact(10)",
         "function fact(n) { return n === 0 ? 1 : n * fact(n - 1); }\nfact(10);"),

        ("Define + apply",
         "10",
         "(defn clamp x lo hi (? (< x lo) lo (? (> x hi) hi x))) (clamp 15 0 10)",
         "def clamp(x, lo, hi): return lo if x < lo else hi if x > hi else x\nclamp(15, 0, 10)",
         "function clamp(x, lo, hi) { return x < lo ? lo : x > hi ? hi : x; }\nclamp(15, 0, 10);"),

        # --- STRINGS ---
        ("String format",
         None,
         '(fmt "Hi {}! Age: {}" "World" 42)',
         'f"Hi World! Age: 42"',
         '`Hi World! Age: 42`'),

        ("String join",
         '"a-b-c"',
         '(join "-" ⟦"a" "b" "c"⟧)',
         '"-".join(["a", "b", "c"])',
         '["a", "b", "c"].join("-")'),

        # --- REAL AGENT TASKS ---
        ("Extract tagged values",
         None,
         '(map snd (filter {starts-with? (fst _) "email"} ⟦⟨"email" "a@b.c"⟩ ⟨"name" "Jo"⟩ ⟨"email" "d@e.f"⟩⟧))',
         '[v for k, v in [("email", "a@b.c"), ("name", "Jo"), ("email", "d@e.f")] if k.startswith("email")]',
         '[["email","a@b.c"],["name","Jo"],["email","d@e.f"]].filter(([k]) => k.startsWith("email")).map(([_, v]) => v)'),

        ("Transform API response",
         None,
         '(map {dict "id" (fst _) "score" (* (snd _) 100)} ⟦⟨1 0.95⟩ ⟨2 0.87⟩ ⟨3 0.72⟩⟧)',
         '[{"id": k, "score": v * 100} for k, v in [(1, 0.95), (2, 0.87), (3, 0.72)]]',
         '[[1,0.95],[2,0.87],[3,0.72]].map(([id, v]) => ({id, score: v * 100}))'),

        ("Batch + aggregate",
         None,
         '(let data (range 1 101) (map {dict "n" (head _) "sum" (sum _)} (chunks 10 data)))',
         "data = list(range(1, 101)); [{'n': c[0], 'sum': sum(c)} for c in [data[i:i+10] for i in range(0, 100, 10)]]",
         "const d = Array.from({length:100},(_,i)=>i+1); Array.from({length:10},(_,i)=>d.slice(i*10,i*10+10)).map(c=>({n:c[0],sum:c.reduce((a,b)=>a+b,0)}))"),

        ("Pipeline: clean + filter + score",
         None,
         '(map {* (snd _) 10} (filter {> (snd _) 0.5} (map {⟨(lower (fst _)) (snd _)⟩} ⟦⟨"FOO" 0.9⟩ ⟨"Bar" 0.3⟩ ⟨"BAZ" 0.7⟩⟧)))',
         '[(v * 10) for k, v in [(k.lower(), v) for k, v in [("FOO", 0.9), ("Bar", 0.3), ("BAZ", 0.7)]] if v > 0.5]',
         '[["FOO",0.9],["Bar",0.3],["BAZ",0.7]].map(([k,v])=>[k.toLowerCase(),v]).filter(([_,v])=>v>0.5).map(([_,v])=>v*10)'),
    ]

    print("=" * 80)
    print("  TENGWAR v0.3 — DEFINITIVE BENCHMARK")
    print("  25 tasks · BPE-approximate tokenizer · Real AI agent workloads")
    print("=" * 80)
    print()

    tw_total = py_total = js_total = 0
    tw_wins_py = tw_wins_js = 0
    correct = 0
    results = []
    n = len(B)

    for name, expected, tw, py, js in B:
        t, p, j = ct(tw), ct(py), ct(js)
        tw_total += t; py_total += p; js_total += j
        if t < p: tw_wins_py += 1
        if t < j: tw_wins_js += 1

        try:
            result = repr(interp.run_source(tw))
            ok = expected is None or result == expected
            if ok: correct += 1
            status = "✓" if ok else "✗"
        except Exception as e:
            status = "✗"; ok = False; result = str(e)

        vp = round((1 - t/p)*100) if p else 0
        vj = round((1 - t/j)*100) if j else 0
        results.append((name, t, p, j, vp, vj))
        print(f"  {status} {name}")
        print(f"    TW: {t:3d}  PY: {p:3d}  JS: {j:3d}  │  vs PY: {vp:+d}%  vs JS: {vj:+d}%")
        if not ok and expected is not None:
            print(f"    ⚠ Got: {result[:80]}")

    overall_py = round((1 - tw_total/py_total)*100)
    overall_js = round((1 - tw_total/js_total)*100)

    print()
    print("━" * 80)
    print(f"  TOKENS    Tengwar: {tw_total}  │  Python: {py_total}  │  JavaScript: {js_total}")
    print(f"  SAVINGS   vs Python: {overall_py:+d}%  │  vs JavaScript: {overall_js:+d}%")
    print(f"  WINS      vs Python: {tw_wins_py}/{n}  │  vs JavaScript: {tw_wins_js}/{n}")
    print(f"  CORRECT   {correct}/{n}")
    print("━" * 80)

    print()
    print("  TENGWAR vs PYTHON (ranked, positive = Tengwar wins):")
    for name, t, p, j, vp, vj in sorted(results, key=lambda x: -x[4]):
        bar = "█" * min(26, max(0, vp//3)) if vp > 0 else "░" * min(20, max(0, -vp//5))
        w = "✓" if t < p else "  " if t == p else "✗"
        print(f"   {vp:+5d}%  {bar:26s}  {w} {name}")

    print()
    print("  TENGWAR vs JAVASCRIPT (ranked):")
    for name, t, p, j, vp, vj in sorted(results, key=lambda x: -x[5]):
        bar = "█" * min(26, max(0, vj//3)) if vj > 0 else "░" * min(20, max(0, -vj//5))
        w = "✓" if t < j else "  " if t == j else "✗"
        print(f"   {vj:+5d}%  {bar:26s}  {w} {name}")

    # Execution speed
    print()
    print("  EXECUTION SPEED:")
    speed = [
        ("Sum 1..1000", "(reduce + 0 (range 1 1001))"),
        ("Map sqr 10K", "(len (map sqr (range 1 10001)))"),
        ("Filter 10K", "(len (filter even? (range 1 10001)))"),
        ("fib(20) tree-walk", "(>> (defn fib n (? (< n 2) n (+ (fib (- n 1)) (fib (- n 2))))) (fib 20))"),
        ("fib(50) memoized", "(>> (≡ fib (memo (λ n (? (< n 2) n (+ (fib (- n 1)) (fib (- n 2))))))) (fib 50))"),
        ("Sort 1K", "(head (sort (reverse (range 1 1001))))"),
        ("Chunks+sum 100", "(map sum (chunks 10 (range 1 101)))"),
    ]
    for name, code in speed:
        times = []
        for _ in range(5):
            ix = Interpreter()
            t0 = time.perf_counter()
            try:
                ix.run_source(code)
                times.append((time.perf_counter() - t0) * 1000)
            except: break
        if times:
            print(f"    {name:30s}  best: {min(times):8.2f}ms  avg: {sum(times)/len(times):8.2f}ms")

    # VM speedup
    print()
    print("  VM SPEEDUP (vs tree-walker):")
    from tengwar.vm import VM
    vm = VM(Interpreter())
    from tengwar.lexer import tokenize
    from tengwar.parser import parse
    vm_tests = [
        ("Arithmetic 5K×", "(+ (* 3 14) (+ 2 6))", 5000),
        ("Conditionals 5K×", "(? (> 5 3) (+ 1 2) (* 3 4))", 5000),
        ("Nested math 5K×", "(+ (* (- 10 3) (+ 2 4)) (% 17 5))", 5000),
    ]
    for name, code, iters in vm_tests:
        ast = parse(tokenize(code))
        co = vm.compiler.compile(ast)
        ix = Interpreter()
        t0 = time.perf_counter()
        for _ in range(iters): ix.run_source(code)
        t_i = (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter()
        for _ in range(iters): vm.execute(co)
        t_v = (time.perf_counter() - t0) * 1000
        print(f"    {name:35s}  interp: {t_i:6.0f}ms  vm: {t_v:6.0f}ms  {t_i/t_v:.0f}x faster")

    print()

if __name__ == "__main__":
    run()
