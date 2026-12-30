# Tengwar in one page

Tengwar is Python syntax with Python behaviour, checked before it runs and compiled to machine code. Write ordinary Python 3 in a `.tw` file. A program that runs prints exactly what CPython prints.

**Types** are inferred. Annotate function parameters (`def f(xs: list[int], k: int = 3) -> int:`) so callers are checked and the function can be tested. Give each variable one type; use `X | None` where a value can be missing, and test `is None` before using it.

**Works:** everything in everyday Python: ints of any size, f-strings, comprehensions, generators, closures, decorators, `*args`/`**kwargs`, classes with inheritance and special methods, properties, `@dataclass`, `Enum`, `NamedTuple`, `Protocol`, `match`, `try/except/finally`, `with`, `assert`, `:=`.

**Modules:** math, collections, heapq, bisect, itertools, functools, random, statistics, json, re, datetime, decimal, fractions, string, textwrap, csv, io, hashlib, hmac, base64, zlib (checksums), struct, uuid, secrets, copy, operator, dataclasses, enum, typing, types, abc, inspect, contextlib, logging, argparse, os, pathlib, sys, time, calendar, graphlib, queue, html, urllib.parse, shlex, fnmatch, pprint, warnings, traceback, platform.

**Not here:** pip packages, other imports (such as unittest, asyncio, threading, subprocess), `async`, `eval`/`exec`, complex numbers, network access. Write tests as `test_` functions, as below.

**Safe by default:** files and environment variables are blocked unless the run allows them: `--allow read,write,env`.

**Tests live in the code**, and `tengwar check` runs them all:
```python
def clamp(x: int, lo: int, hi: int) -> int:
    """Keep x inside lo..hi.

    >>> clamp(12, 0, 10)
    10
    """
    assert lo <= hi              # leading asserts say which inputs are accepted
    r = min(max(x, lo), hi)
    assert lo <= r <= hi         # any other assert must hold for every input
    return r

def test_clamp_twice(x: int):    # tried on random x
    assert clamp(clamp(x, 0, 9), 0, 9) == clamp(x, 0, 9)
```
Random inputs come from the parameter types. A failure is reported with the smallest input that causes it.

**Commands:** `tengwar check FILE` (types, examples, tests, random inputs) · `tengwar run FILE` · `tengwar fix FILE` (applies the fixes that errors offer). Add `--json` for JSON.

**Workflow:** write the file, run `tengwar check`, repair what it reports, then `tengwar run`.
