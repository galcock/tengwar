# Tengwar

**The programming language for AI.** Models write the Python they already know. Tengwar checks it, tests it, and compiles it to machine code, inside a sandbox.

```bash
pip install tengwar
```

```python
# mean.tw
def mean(xs: list[float]) -> float:
    """
    >>> mean([1, 2, 3])
    2.0
    """
    return sum(xs) / len(xs)
```

```
$ tengwar check mean.tw
mean.tw:7:12: warning W501: `mean([])` fails with ZeroDivisionError: division by zero
  7 |     return sum(xs) / len(xs)
    |            ^^^^^^^^^^^^^^^^^
  help: handle this case, or start `mean` with an `assert` saying which inputs it accepts; there, xs = []
ok, with 1 warning; tested 1 example, 1 function on 200 random inputs (2 ms)
```

Nobody wrote a test for the empty list. `tengwar check` found it anyway.

## Why another language

Most languages made for AI ask the model to learn new syntax. Models are then worse at it than at Python, and a long manual has to go into every prompt. Tengwar takes the other road: the syntax and the behaviour are Python's, and everything around them is built for a model that writes, checks and repairs in a loop.

- **Nothing to learn.** A program that runs prints exactly what CPython prints. The whole language card is [one page](https://www.tengwar.ai/v1/learn), about 600 tokens, and most models do fine without it.
- **Errors found before running.** Types are inferred for the whole program, so most code needs no annotations.
- **Tests nobody had to write.** `check` runs the examples in docstrings and the `test_` functions, then tries every function on 200 random inputs and reports the smallest one that breaks it.
- **Errors made for models.** Each names one cause, shows the line and the values of the variables, and offers an exact edit when there is one. `tengwar fix` applies them. `--json` gives them as data.
- **Fast.** Compiled to machine code in a few milliseconds, with no warm-up, on macOS and Linux. On Windows programs are interpreted for now.
- **Safe to run.** No network. No files or environment variables unless you pass `--allow`. Limits on time and memory.

## Use it from an AI tool

Tengwar is an MCP server with four tools: `tengwar_run`, `tengwar_check`, `tengwar_fix` and `tengwar_learn`.

```bash
claude mcp add tengwar -- uvx tengwar mcp
```

```json
{ "mcpServers": { "tengwar": { "command": "uvx", "args": ["tengwar", "mcp"] } } }
```

From Python:

```python
import tengwar
tengwar.run("print(sum(range(10)))")["stdout"]   # '45\n'
tengwar.check(code)["diagnostics"]
tengwar.fix(code)["code"]
```

From JavaScript, in Node, Deno or the browser (`npm install https://www.tengwar.ai/tengwar-lang-1.0.0.tgz`):

```js
import { run, check, tools } from "tengwar-lang";
(await run("print(6 * 7)")).stdout; // "42\n"
```

## Commands

```
tengwar run FILE [ARGS]     run a program (`-` reads it from standard input, `-c CODE` takes it as text)
tengwar check FILE          find type errors, run its examples and tests, try random inputs
tengwar fix FILE            repair mistakes that have one obvious repair
tengwar learn               the whole language on one page, for a model's prompt
tengwar mcp                 serve run, check and fix to AI tools over MCP
```

## Speed

Whole runs in milliseconds, start-up and compiling included. Best of five on an Apple M3 Pro, against Python 3.15.2 and Node 24.1.

| | Tengwar | Python | Node | vs Python | vs Node |
|---|--:|--:|--:|--:|--:|
| fib | 42 | 643 | 91 | 15x | 2.1x |
| heap | 54 | 173 | 93 | 3.2x | 1.7x |
| lcs | 49 | 441 | 73 | 9.0x | 1.5x |
| mandel | 23 | 372 | 48 | 16x | 2.1x |
| matmul | 23 | 320 | 47 | 14x | 2.1x |
| nbody | 27 | 1447 | 58 | 54x | 2.2x |
| queens | 5 | 20 | 31 | 3.8x | 5.9x |
| sieve | 34 | 297 | 95 | 8.8x | 2.8x |
| trees | 16 | 500 | 56 | 31x | 3.5x |
| words | 75 | 225 | 201 | 3.0x | 2.7x |

These are loops, numbers and data structures, which is where a compiler helps. Not every program gets one. When a program uses something the compiler does not handle yet, such as a generator, a regular expression or an integer past 64 bits, all of it runs in Tengwar's interpreter: the same output, but heavy loops there take one to three times as long as in Python. Short scripts still finish sooner than in Python, because Tengwar starts in a few milliseconds. `tengwar run --verbose` says which engine ran and why. `python3 bench/run.py` repeats the table.

## How it is tested

- Random typed programs, thousands per run, compared with CPython line by line ([`tests/tools/fuzz.py`](https://github.com/galcock/tengwar/blob/main/tests/tools/fuzz.py)).
- HumanEval's 164 reference solutions run unchanged, with their tests: 163 pass. The other one calls `eval`.
- 50 everyday scripts of 70 to 150 lines, kept aside while the engine was being built. On their first run all 50 printed exactly what CPython prints. `check` wrongly complained about 3 of them, since fixed.
- 1,457 mistakes planted in 140 working programs, such as a misspelled name, a missing argument or a forgotten `return`: `check` caught 93%.
- Running `check` on those solutions raises no false type errors. It does report four wrong examples in HumanEval's own docstrings (problems 47 and 116), which Python's `doctest` confirms.

## What is missing

pip packages, network access, `async`, threads, `eval` and `exec`, complex numbers, and the less common parts of the standard library (`unittest`, `subprocess`, `sqlite3` and others). The [language card](https://www.tengwar.ai/v1/learn) lists the modules that work. Tengwar says so in one clear error instead of failing halfway. One difference from Python: sets keep insertion order.

## History

Tengwar is one of the first languages made for AI to write. Work began in February 2026, and [version 0.3](https://pypi.org/project/tengwar/0.3.1/) reached PyPI on 6 February 2026. Version 1.0 is a new language with a new compiler, written in Rust. The first design is kept under [`legacy/`](https://github.com/galcock/tengwar/tree/main/legacy).

MIT license. [tengwar.ai](https://www.tengwar.ai) · [Docs](https://www.tengwar.ai/docs) · [Try it in the browser](https://www.tengwar.ai/playground)

<!-- mcp-name: io.github.galcock/tengwar -->
