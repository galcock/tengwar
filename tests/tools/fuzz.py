"""Random programs: Tengwar must print exactly what CPython prints.
usage: fuzz.py [count] [first seed] [tengwar args...]"""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
exe = os.environ.get("TENGWAR") or os.path.join(here, "../../target/release/tengwar")
count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
first = int(sys.argv[2]) if len(sys.argv) > 2 else 1
args = sys.argv[3:] or ["--engine=native"]
T = ["int", "float", "bool", "str", "list[int]", "list[str]", "list[float]", "dict[str, int]", "dict[int, str]", "set[int]", "tuple[int, str]", "list[tuple[int, int]]", "int | None", "P", "list[list[int]]"]

class Gen:
    def __init__(g, seed):
        g.r = random.Random(seed); g.n = 0; g.funcs = []; g.lines = []; g.loop = 0; g.ret = None
    def name(g): g.n += 1; return f"v{g.n}"
    def pick(g, *o): return g.r.choice(o)
    def var(g, env, t):
        o = [n for n, u in env if u == t]
        return g.r.choice(o) if o else None
    def e(g, t, env, d=0):
        v = g.var(env, t)
        if v and g.r.random() < (0.45 if d < 2 else 0.8): return v
        if d > 3: return g.lit(t, env)
        fs = [f for f in g.funcs if f[2] == t]
        if fs and g.r.random() < 0.15 and d < 2:
            f = g.r.choice(fs)
            return f"{f[0]}({', '.join(g.e('int' if a == 'float' and g.r.random() < 0.3 else a, env, d + 1) for a in f[1])})"
        return getattr(g, "x_" + "".join(c if c.isalnum() else "_" for c in t))(env, d + 1)
    def lit(g, t, env):
        r = g.r
        if t == "int": return str(r.choice([0, 1, 2, 3, 5, 7, 10, -1, -3, 100, r.randrange(-50, 50), r.randrange(10**6)]))
        if t == "float": return r.choice(["0.5", "1.0", "2.25", "-3.75", "0.1", "1e3", "7.0", "-0.0"])
        if t == "bool": return r.choice(["True", "False"])
        if t == "str": return repr(r.choice(["", "a", "abc", "hello world", "x,y,z", "Ab1", "  pad ", "héé", "42", "-7", "3.5", "aXbXc"]))
        if t == "int | None": return r.choice(["None", "3", "-2"])
        if t == "P": return f"P({g.lit('int', env)}, {g.lit('str', env)})"
        if t == "tuple[int, str]": return f"({g.lit('int', env)}, {g.lit('str', env)})"
        i = lambda u, n=None: ", ".join(g.lit(u, env) for _ in range(r.randrange(1, 5) if n is None else n))
        if t == "list[int]": return f"[{i('int')}]"
        if t == "list[str]": return f"[{i('str')}]"
        if t == "list[float]": return f"[{i('float')}]"
        if t == "set[int]": return "{" + i("int") + "}"
        if t == "dict[str, int]": return "{" + ", ".join(f"{g.lit('str', env)}: {g.lit('int', env)}" for _ in range(r.randrange(1, 4))) + "}"
        if t == "dict[int, str]": return "{" + ", ".join(f"{g.lit('int', env)}: {g.lit('str', env)}" for _ in range(r.randrange(1, 4))) + "}"
        if t == "list[tuple[int, int]]": return "[" + ", ".join(f"({i('int', 2)})" for _ in range(r.randrange(1, 4))) + "]"
        if t == "list[list[int]]": return "[" + ", ".join(f"[{i('int')}]" for _ in range(r.randrange(1, 4))) + "]"
        raise Exception(t)
    def x_int(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(34)
        if k < 6: return f"({E('int')} {g.pick('+', '-', '*')} {E('int')})"
        if k == 6: return f"({E('int')} {g.pick('//', '%')} {g.pick(E('int'), '7', '-3', '8', '(' + E('int') + ' or 1)')})"
        if k == 7: return f"({E('int')} {g.pick('&', '|', '^')} {E('int')})"
        if k == 8: return f"({E('int')} {g.pick('<<', '>>')} ({E('int')} % 6))"
        if k == 9: return f"(-{E('int')})"
        if k == 10: return f"abs({E('int')})"
        if k == 11: return f"len({E(g.pick('str', 'list[int]', 'dict[str, int]', 'set[int]', 'list[str]'))})"
        if k == 12: return f"sum({E('list[int]')})"
        if k == 13: return f"{E('list[int]')}[{E('int')} % 3]"
        if k == 14: return f"({E('int')} if {E('bool')} else {E('int')})"
        if k == 15: return f"{E('dict[str, int]')}.get({E('str')}, {E('int')})"
        if k == 16: return f"{E('dict[str, int]')}[{E('str')}]"
        if k == 17: return f"{g.pick('max', 'min')}({E('int')}, {E('int')})"
        if k == 18: return f"{g.pick('max', 'min')}({E('list[int]')})"
        if k == 19: return f"int({E('str')})"
        if k == 20: return f"int({E('float')})"
        if k == 21: return f"{E('P')}.a"
        if k == 22: return f"{E('tuple[int, str]')}[0]"
        if k == 23: return f"{E('str')}.{g.pick('find', 'count')}({E('str')})"
        if k == 24: return f"ord({E('str')}[0])"
        if k == 25: return f"sum({E('int')} * i_ for i_ in range({E('int')} % 5))"
        if k == 26: return f"{E('list[int]')}.{g.pick('index', 'count')}({E('int')})"
        if k == 27: return f"({E('int | None')} or {E('int')})"
        if k == 28: return f"round({E('float')})"
        if k == 29: return f"({E('int')} ** ({E('int')} % 4))"
        if k == 30: return f"({E('int')} * {E('int')} % 1000007)"
        if k == 31: return f"{E('P')}.m({E('int')})"
        if k == 32: return f"divmod({E('int')}, {g.pick('7', '-4', E('int'))})[{g.pick(0, 1)}]"
        return g.lit("int", env)
    def x_float(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(14)
        if k < 4: return f"({E('float')} {g.pick('+', '-', '*')} {E(g.pick('float', 'int'))})"
        if k == 4: return f"({E('int')} / {g.pick(E('int'), '4', '3')})"
        if k == 5: return f"({E('float')} / {g.pick(E('float'), '2.0')})"
        if k == 6: return f"float({E(g.pick('int', 'str'))})"
        if k == 7: return f"abs({E('float')})"
        if k == 8: return f"round({E('float')}, {g.pick(0, 1, 2)})"
        if k == 9: return f"math.sqrt(abs({E('float')}))"
        if k == 10: return f"sum({E('list[float]')}, 0.0)"
        if k == 11: return f"({E('float')} {g.pick('//', '%')} {g.pick('2.5', '-0.75', '3')})"
        if k == 12: return f"{g.pick('max', 'min')}({E('float')}, {E('float')})"
        return g.lit("float", env)
    def x_bool(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(14); c = g.pick("<", "<=", ">", ">=", "==", "!=")
        if k < 3: return f"({E('int')} {c} {E('int')})"
        if k == 3: return f"({E('str')} {c} {E('str')})"
        if k == 4: return f"({E('float')} {c} {E(g.pick('float', 'int'))})"
        if k == 5: return f"({E('bool')} {g.pick('and', 'or')} {E('bool')})"
        if k == 6: return f"(not {E('bool')})"
        if k == 7: return f"({E('int')} {g.pick('in', 'not in')} {E(g.pick('list[int]', 'set[int]', 'dict[int, str]'))})"
        if k == 8: return f"({E('str')} {g.pick('in', 'not in')} {E(g.pick('str', 'list[str]', 'dict[str, int]'))})"
        if k == 9:
            t = g.pick("list[int]", "tuple[int, str]", "list[tuple[int, int]]", "set[int]", "P", "dict[str, int]")
            return f"({E(t)} {g.pick('==', '!=')} {E(t)})"
        if k == 10: return f"{g.pick('any', 'all')}(x_ {c} {E('int')} for x_ in {E('list[int]')})"
        if k == 11: return f"({E('int')} < {E('int')} <= {E('int')})"
        if k == 12: return f"({E('int | None')} is {g.pick('None', 'not None')})"
        return f"{E('str')}.{g.pick('isdigit', 'isalpha', 'islower', 'isupper', 'isspace')}()"
    def x_str(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(21)
        if k < 3: return f"({E('str')} + {E('str')})"
        if k == 3: return f"str({E(g.pick('int', 'float', 'bool', 'list[int]', 'P', 'dict[str, int]', 'int | None'))})"
        if k == 4: return f"{E('str')}[{g.pick('', E('int'))}:{g.pick('', E('int'))}{g.pick('', ':-1', ':2')}]"
        if k == 5: return f"{E('str')}[{E('int')} % 4]"
        if k == 6: return f"({E('str')} * ({E('int')} % 4))"
        if k == 7: return f"{E('str')}.{g.pick('upper', 'lower', 'strip', 'title', 'swapcase', 'capitalize', 'lstrip')}()"
        if k == 8: return f"{E('str')}.replace({E('str')}, {E('str')})"
        if k == 9: return f"{g.pick(repr(','), repr(''), repr('-'))}.join({E('list[str]')})"
        if k == 10: return "f\"" + "{" + g.sim("int", env) + g.pick("", ":5", ":03d", ":,", ":x", ":>4", ":+d") + "}|{" + g.sim("float", env) + g.pick("", ":.2f", ":8.3f", ":e", ":g") + "}\""
        if k == 11: return f"({E('str')} if {E('bool')} else {E('str')})"
        if k == 12: return f"{E('P')}.b"
        if k == 13: return f"{E('tuple[int, str]')}[1]"
        if k == 14: return f"repr({E(g.pick('str', 'float', 'list[str]', 'tuple[int, str]', 'list[list[int]]', 'dict[int, str]'))})"
        if k == 15: return f"{E('dict[int, str]')}.get({E('int')}, {E('str')})"
        if k == 16: return f"chr(97 + {E('int')} % 26)"
        if k == 17: return f"{E('str')}.{g.pick('center', 'ljust', 'rjust', 'zfill')}({g.pick(3, 6, 9)})"
        if k == 18: return f"max({E('list[str]')}, key=len)"
        return g.lit("str", env)
    def sim(g, t, env): return g.var(env, t) or g.lit(t, env)
    def x_list_int_(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(17)
        if k == 0: return f"({E('list[int]')} + {E('list[int]')})"
        if k == 1: return f"[x_ {g.pick('*', '+', '-')} {E('int')} for x_ in {E('list[int]')}]"
        if k == 2: return f"[x_ for x_ in {E('list[int]')} if x_ {g.pick('<', '>', '!=')} {E('int')}]"
        if k == 3: return f"sorted({g.pick(E('list[int]') + g.pick('', ', reverse=True', ', key=lambda k_: -k_', ', key=lambda k_: k_ % 3'), E('set[int]'))})"
        if k == 4: return f"{E('list[int]')}[{g.pick('', E('int'))}:{g.pick('', E('int'))}{g.pick('', ':-1', ':2')}]"
        if k == 5: return f"list(range({E('int')} % 9))"
        if k == 6: return f"list(range({E('int')} % 9, {E('int')} % 20 - 5, {g.pick('-1', '2', '3', '-2')}))"
        if k == 7: return f"({E('list[int]')} * ({E('int')} % 3))"
        if k == 8: return f"[len(s_) for s_ in {E('list[str]')}]"
        if k == 9: return f"list({E('dict[str, int]')}.values())"
        if k == 10: return f"[a_ + b_ for a_, b_ in {E('list[tuple[int, int]]')}]"
        if k == 11: return f"[a_ * b_ for a_, b_ in zip({E('list[int]')}, {E('list[int]')})]"
        if k == 12: return f"[i_ + x_ for i_, x_ in enumerate({E('list[int]')})]"
        if k == 13: return f"list(reversed({E('list[int]')}))"
        if k == 14: return f"list(map(lambda q_: q_ + {E('int')}, {E('list[int]')}))"
        if k == 15: return f"[y_ for r_ in {E('list[list[int]]')} for y_ in r_]"
        return g.lit("list[int]", env)
    def x_list_str_(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(9)
        if k == 0: return f"{E('str')}.split({g.pick('', repr(','), repr(' '), repr('X'))})"
        if k == 1: return f"[str(x_) for x_ in {E('list[int]')}]"
        if k == 2: return f"sorted({E('list[str]')}{g.pick('', ', reverse=True', ', key=len', ', key=lambda s_: (len(s_), s_)')})"
        if k == 3: return f"list({E('dict[str, int]')})"
        if k == 4: return f"[c_ for c_ in {E('str')}]"
        if k == 5: return f"({E('list[str]')} + {E('list[str]')})"
        if k == 6: return f"[s_ + {E('str')} for s_ in {E('list[str]')} if s_]"
        return g.lit("list[str]", env)
    def x_list_float_(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(5)
        if k == 0: return f"[x_ / 2 for x_ in {E('list[int]')}]"
        if k == 1: return f"sorted({E('list[float]')})"
        if k == 2: return f"[f_ * {E('float')} for f_ in {E('list[float]')}]"
        return g.lit("list[float]", env)
    def x_dict_str__int_(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(5)
        if k == 0: return "{" + f"s_: len(s_) for s_ in {E('list[str]')}" + "}"
        if k == 1: return "{" + f"k_: v_ + {E('int')} for k_, v_ in {E('dict[str, int]')}.items() if v_ != {E('int')}" + "}"
        if k == 2: return f"dict(zip({E('list[str]')}, {E('list[int]')}))"
        if k == 3: return f"({E('dict[str, int]')} | {E('dict[str, int]')})"
        return g.lit("dict[str, int]", env)
    def x_dict_int__str_(g, env, d):
        E = lambda t: g.e(t, env, d)
        if g.r.random() < 0.5: return "{" + f"i_: str(i_ * i_) for i_ in {E(g.pick('list[int]', 'set[int]'))} if i_ > 0" + "}" if False else "{" + f"i_: str(i_ * i_) for i_ in {E('list[int]')}" + "}"
        return g.lit("dict[int, str]", env)
    def x_set_int_(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(4)
        if k == 0: return f"set({E('list[int]')})"
        if k == 1: return f"({E('set[int]')} {g.pick('|', '&', '-', '^')} {E('set[int]')})"
        if k == 2: return "{" + f"x_ % 5 for x_ in {E('list[int]')}" + "}"
        return g.lit("set[int]", env)
    def x_tuple_int__str_(g, env, d): return f"({g.e('int', env, d)}, {g.e('str', env, d)})"
    def x_list_tuple_int__int__(g, env, d):
        E = lambda t: g.e(t, env, d)
        k = g.r.randrange(4)
        if k == 0: return f"list(zip({E('list[int]')}, {E('list[int]')}))"
        if k == 1: return f"list(enumerate({E('list[int]')}))"
        if k == 2: return f"sorted({E('list[tuple[int, int]]')}{g.pick('', ', key=lambda t_: t_[1]', ', key=lambda t_: (-t_[1], t_[0])')})"
        return g.lit("list[tuple[int, int]]", env)
    def x_list_list_int__(g, env, d):
        E = lambda t: g.e(t, env, d)
        if g.r.random() < 0.5: return f"[{E('list[int]')} for _ in range({E('int')} % 3 + 1)]"
        return f"[{E('list[int]')}, {E('list[int]')}]"
    def x_int___None(g, env, d): return g.pick("None", g.e("int", env, d), f"({g.e('int', env, d)} if {g.e('bool', env, d)} else None)")
    def x_P(g, env, d): return f"P({g.e('int', env, d)}, {g.e('str', env, d)})"

    def show(g, t, v): return f"sorted({v})" if t == "set[int]" else v
    def put(g, ind, s): g.lines.append("    " * ind + s)
    def body(g, ind, env, n, depth):
        env = list(env); was = len(g.lines)
        for _ in range(n): g.stmt(ind, env, depth)
        if len(g.lines) == was: g.put(ind, "pass")
        return env
    def stmt(g, ind, env, depth):
        r = g.r; k = r.randrange(26); E = lambda t: g.e(t, env)
        if k < 6:
            t = r.choice(T); n = g.name(); e = E('int' if t == "float" and r.random() < 0.2 else t)
            g.put(ind, f"{n}: {t} = {e}" if r.random() < 0.5 or "None" in t or "[" in t and "[]" in e else f"{n} = {e}"); env.append((n, t))
        elif k < 9:
            own = [x for x in env if x[0].startswith("v")]
            if own:
                n, t = r.choice(own)
                if t == "int" and r.random() < 0.6: g.put(ind, f"{n} {g.pick('+=', '-=', '*=')} {E('int')} % 100")
                elif t == "str" and r.random() < 0.5: g.put(ind, f"{n} += {E('str')}")
                else: g.put(ind, f"{n} = {E(t)}")
        elif k == 9:
            v = g.var(env, "list[int]")
            if v: g.put(ind, g.pick(f"{v}.append({E('int')})", f"{v}[{E('int')} % 3] = {E('int')}", f"{v}.sort()", f"{v}.extend({E('list[int]')}[:4])", f"{v}.insert({E('int')}, {E('int')})", f"{v}.reverse()", f"print({v}.pop())", f"{v}.remove({E('int')})", f"del {v}[0]"))
        elif k == 10:
            v = g.var(env, "dict[str, int]")
            if v: g.put(ind, g.pick(f"{v}[{E('str')}] = {E('int')}", f"{v}.pop({E('str')}, None)", f"{v}.setdefault({E('str')}, {E('int')})", f"{v}[{E('str')}] += 1", f"{v}.update({E('dict[str, int]')})", f"del {v}[{E('str')}]"))
        elif k == 11:
            v = g.var(env, "set[int]")
            if v: g.put(ind, g.pick(f"{v}.add({E('int')})", f"{v}.discard({E('int')})", f"{v} |= {E('set[int]')}", f"{v}.remove({E('int')})"))
        elif k == 12:
            v = g.var(env, "P")
            if v: g.put(ind, g.pick(f"{v}.a += {E('int')} % 50", f"{v}.b = {E('str')}"))
        elif k < 16:
            t = r.choice(T); g.put(ind, f"print({g.show(t, E(t))}, {E('int')})")
        elif k < 19 and depth < 3:
            g.put(ind, f"if {E('bool')}:"); g.body(ind + 1, env, r.randrange(1, 4), depth + 1)
            if r.random() < 0.6: g.put(ind, "else:"); g.body(ind + 1, env, r.randrange(1, 3), depth + 1)
        elif k < 22 and depth < 3 and g.loop < 2:
            g.loop += 1; n = "i" + g.name()
            t, it = g.pick(("int", f"range({E('int')} % 6)"), ("int", E("list[int]")), ("str", E("list[str]")), ("str", E("str")), ("str", E("dict[str, int]")))
            if t == "int" and "range" not in it or t == "str": it = f"list({it})[:5]"
            g.put(ind, f"for {n} in {it}:"); inner = env + [(n, t)]
            g.body(ind + 1, inner, r.randrange(1, 4), depth + 1)
            if r.random() < 0.3: g.put(ind + 1, f"if {g.e('bool', inner)}:"); g.put(ind + 2, g.pick("break", "continue"))
            g.loop -= 1
        elif k < 25 and depth < 3:
            g.put(ind, "try:"); g.body(ind + 1, env, r.randrange(1, 4), depth + 1)
            if r.random() < 0.3: g.put(ind + 1, f"if {E('bool')}:"); g.put(ind + 2, f"raise {g.pick('ValueError', 'KeyError', 'RuntimeError')}({E('str')})")
            ex = g.pick("ValueError", "(KeyError, IndexError)", "Exception", "ZeroDivisionError", "LookupError")
            g.put(ind, f"except {ex} as ex_:"); g.put(ind + 1, "print(type(ex_).__name__, ex_)")
            g.body(ind + 1, env, r.randrange(0, 2), depth + 1)
            if r.random() < 0.3: g.put(ind, "finally:"); g.put(ind + 1, f"print('fin', {E('int')})")
        elif g.ret and r.random() < 0.4 and ind > 1: g.put(ind, f"return {E(g.ret)}")
    def program(g):
        g.lines = ["import math", "from dataclasses import dataclass", "@dataclass", "class P:", "    a: int", "    b: str", "    def m(self, k: int) -> int:", "        return self.a * 2 + k"]
        for i in range(g.r.randrange(1, 4)):
            ps = [(f"p{j}", g.r.choice(T)) for j in range(g.r.randrange(0, 4))]; g.ret = g.r.choice(T)
            ann = g.r.random() < 0.7
            g.put(0, f"def f{i}({', '.join(n + (': ' + t if ann or 'None' in t else '') for n, t in ps)})" + (f" -> {g.ret}:" if ann or 'None' in g.ret else ":"))
            env = g.body(1, ps, g.r.randrange(1, 6), 0); g.put(1, f"return {g.e(g.ret, env)}")
            g.funcs.append((f"f{i}", [t for _, t in ps], g.ret))
        g.ret = None
        for _ in range(4):
            # An error ends one part, not the whole program.
            g.put(0, "try:")
            for n, t in g.body(1, [], g.r.randrange(3, 9), 0): g.put(1, f"print({g.show(t, n)})")
            g.put(0, "except Exception as ex_:"); g.put(1, "print('!', type(ex_).__name__, ex_)")
        if g.r.random() < 0.2: g.body(0, [], 4, 0)
        return "\n".join(g.lines) + "\n"

tmp = tempfile.mkdtemp()
def one(seed):
    p = f"{tmp}/{seed}.tw"
    open(p, "w").write(Gen(seed).program())
    def go(c):
        try: x = subprocess.run(c, capture_output=True, text=True, timeout=10); return x.returncode, x.stdout, x.stderr
        except subprocess.TimeoutExpired: return "timeout", "", ""
        except UnicodeDecodeError: return "bad text", "", ""
    a, b = go([sys.executable, "-W", "ignore", p]), go([exe, *args, p])
    if a[0] == "timeout" or "exceeds the limit" in a[2] or "MemoryError" in a[2]: return seed, "skip", ""
    if "SyntaxError" in a[2] or "IndentationError" in a[2]: return seed, "broken", ""
    if b[0] == 98: return seed, "slow", b[2].strip().splitlines()[-1] if b[2] else ""
    if b[0] == 99: return seed, "again", ""
    if a[1] != b[1] or (a[0] == 0) != (b[0] == 0):
        x, y = a[1].splitlines() + [a[2].strip().splitlines()[-1] if a[0] else "ok"], b[1].splitlines() + [b[2].strip()[-200:] if b[0] else "ok"]
        i = next((i for i, (m, n) in enumerate(zip(x, y)) if m != n), min(len(x), len(y)) - 1)
        return seed, "BAD", f"line {i}: python {x[i][:150]!r} tengwar {y[i][:200]!r}"
    return seed, "same", ""
with ThreadPoolExecutor(8) as ex: res = list(ex.map(one, range(first, first + count)))
tally = {}
for s, k, w in res: tally[k] = tally.get(k, 0) + 1
for s, k, w in [r for r in res if r[1] == "BAD"][:12]: print(k, s, w)
why = {}
for s, k, w in res:
    if k == "slow":
        w = w.split("because", 1)[-1]; why.setdefault(w, []).append(s)
for w, v in sorted(why.items(), key=lambda x: -len(x[1]))[:12]: print(f"slow x{len(v)}: {w} e.g. {v[:3]}")
if tally.get("broken"): print("the generator made programs Python cannot parse")
print(tally, "again e.g.", [s for s, k, _ in res if k == "again"][:6], "in", tmp)
