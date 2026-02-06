# TENGWAR

### The Symbolic Language Forged for Machine Intelligence

> *Fëanor created the Tengwar — a writing system where every symbol carried maximum meaning in minimum form. We built a programming language on the same principle.*

**[tengwar.ai](https://tengwar.ai)** · Zero ambiguity · Structural regularity · Proof-carrying code

## Try It in 30 Seconds

```bash
git clone https://github.com/galcock/tengwar.git
cd tengwar
python3 main.py examples/quicksort.tw
```

Or launch the REPL:

```bash
python3 main.py
```

**Requirements:** Python 3.10+ · Zero dependencies · 81 tests passing

---

## Why Tengwar?

Every programming language was designed for humans to read. Tengwar asks: what if we designed one for machines to *generate*?

| Problem | Tengwar's solution |
|---|---|
| Ambiguous syntax confuses LLMs | Strict prefix notation, zero lookahead parsing |
| Operator overloading (+ means 3 things) | One symbol = one meaning. Always. |
| Verbose keywords waste tokens | Single-symbol operators: `λ` not `function` |
| No correctness guarantees | Proof assertions: `(⊢ invariant)` |
| Parallelism bolted on | First-class primitive: `(∥ a b c)` |

## What's New in v0.2

**Short lambdas** — `{> _ 5}` instead of `(λ x (> x 5))`

**Bare operators as values** — `(reduce + 0 xs)` instead of `(reduce (λ a b (+ a b)) 0 xs)`

**Dot indexing** — `s.1`, `ranked.0.0` instead of `(nth s 1)`

**Field extractors** — `(map {_.1} data)` extracts second field from each tuple

**New builtins** — `sum`, `product`, `count`, `any`, `all`

### Result: more compact than Python for data pipeline code

```
Python:  sorted(students, key=lambda s: s[1])    → 36 chars
Tengwar: (sort students {_.1})                    → 21 chars  (42% smaller)

Python:  len([s for s in students if s[2] == g])  → 39 chars
Tengwar: (count {= _.2 g} students)               → 26 chars  (33% smaller)

Python:  [s[0] for s in passing]                  → 23 chars
Tengwar: (map {_.0} passing)                       → 19 chars  (17% smaller)
```

## Hello World

```
(println "Hello from Tengwar")
```

## Language Overview

```
;; Functions (# prefix optional)
(:= add (λ x y (+ x y)))
(add 3 4)                               ;; → 7

;; Short lambdas with _
(map {* _ 2} ⟦1 2 3⟧)                  ;; → ⟦2 4 6⟧
(filter {> _ 3} ⟦1 2 3 4 5⟧)           ;; → ⟦4 5⟧

;; Bare operators
(reduce + 0 ⟦1 2 3 4 5⟧)               ;; → 15
(sum ⟦1 2 3⟧)                           ;; → 6

;; Dot indexing on tuples and vectors
(>> ⟨"Alice" 92⟩ → s s.0)              ;; → "Alice"
(map {_.1} ⟦⟨"a" 1⟩ ⟨"b" 2⟩⟧)         ;; → ⟦1 2⟧

;; Recursion
(↺ fac (λ n (? (<= n 1) 1 (* n (fac (- n 1))))))
(fac 10)                                ;; → 3628800

;; Vectors & tuples
⟦1 2 3 4 5⟧
⟨"Alice" 30 true⟩

;; Parallel execution
(∥ (fetch url1) (fetch url2) (query db))

;; Pattern matching
(~ value  0 "zero"  1 "one"  _ "other")

;; Proof assertions (verified at runtime)
(⊢ (!= divisor 0))

;; Sequences with bindings
(>>
  (compute) → x
  (transform x) → y
  (output y))
```

### Quicksort

```
(↺ qsort (λ xs
  (? (empty? xs) ⟦⟧
    (>>
      (head xs) → pivot
      (tail xs) → rest
      (filter {< _ pivot} rest) → lo
      (filter {>= _ pivot} rest) → hi
      (concat (concat (qsort lo) ⟦pivot⟧) (qsort hi))))))
```

### Data Pipeline

```
(:= students ⟦⟨"Alice" 92 "A"⟩ ⟨"Bob" 78 "B"⟩ ⟨"Carol" 95 "A"⟩⟧)
(:= scores (map {_.1} students))
(:= mean (/ (sum scores) (len scores)))
(:= passing (filter {>= _.1 70} students))
(println "Mean:" mean)
(println "Passing:" (map {_.0} passing))
```

### ASCII Fallbacks

Can't type Unicode? Every operator has an ASCII alternative:

| Unicode | ASCII |
|---------|-------|
| `λ`     | `\`   |
| `→`     | `->` |
| `∥`     | `\|\|` |
| `⊢`     | `\|-` |
| `⟨⟩`    | `<\| \|>` |
| `⟦⟧`    | `[\| \|]` |

## CLI Usage

```bash
python3 main.py                    # Start REPL
python3 main.py <file.tw>          # Execute file
python3 main.py --lex <file.tw>    # Show token stream
python3 main.py --ast <file.tw>    # Show AST
python3 main.py --trace <file.tw>  # Execute with trace
python3 main.py --version          # Show version
```

## Tests

```bash
python3 tests/test_all.py
```

81 tests covering literals, arithmetic, comparison, logic, strings, bindings, lambdas, conditionals, recursion, vectors, tuples, sequences, parallelism, pattern matching, mutable state, proofs, higher-order functions, type checks, and ASCII fallbacks.

## Roadmap

- **v0.2** ✓ Short lambdas, bare operators, dot indexing, sum/product/count/any/all
- **v0.3** — Full dependent type system
- **v0.4** — Typed effect system
- **v0.5** — Binary AST format (eliminate text overhead)
- **v0.6** — LLVM/WASM backend
- **v1.0** — Production release

## License

MIT

---

*Built for machine intelligence. Not for human eyes.*
