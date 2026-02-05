# TENGWAR

### The Symbolic Language Forged for Machine Intelligence

> *Fëanor created the Tengwar — a writing system where every symbol carried maximum meaning in minimum form. We built a programming language on the same principle.*

**tengwar.ai** · Zero ambiguity · Maximum semantic density · Proof-carrying code

---

## Why TENGWAR?

| Problem with current languages | TENGWAR's solution |
|---|---|
| Verbose keywords waste tokens | Single-char operators: `λ` not `function` |
| Ambiguous syntax | Strict prefix notation, zero ambiguity |
| No correctness guarantees | Proof assertions: `(⊢ invariant)` |
| Parallelism bolted on | First-class primitive: `(∥ a b c)` |
| Dependency hell | Content-addressed definitions |
| Side effects invisible | Effect tracking in types |

## Quick Start

```bash
# Clone
git clone https://github.com/tengwarlang/tengwar.git
cd tengwar

# REPL
python3 main.py

# Run a program
python3 main.py examples/features.tw
```

**Requirements:** Python 3.10+ (no external dependencies)

## Hello World

```
(println "Hello from TENGWAR")
```

## Language Overview

```
;; Functions
(λ #x #y (+ #x #y)) → #add
(#add 3 4)                           ;; → 7

;; Define
(:= double (λ #n (* #n 2)))
(double 21)                          ;; → 42

;; Conditionals
(? (> x 0) "positive" "non-positive")

;; Recursion
(↺ fac (λ #n (? (<= #n 1) 1 (* #n (fac (- #n 1))))))
(fac 10)                             ;; → 3628800

;; Vectors
⟦1 2 3 4 5⟧
(map (λ #x (* #x #x)) ⟦1 2 3⟧)     ;; → ⟦1 4 9⟧
(filter (λ #x (> #x 2)) ⟦1 2 3 4⟧) ;; → ⟦3 4⟧
(reduce (λ #a #b (+ #a #b)) 0 ⟦1 2 3⟧) ;; → 6

;; Tuples
⟨"Alice" 30 true⟩
(fst ⟨1 2⟩)                          ;; → 1

;; Parallel execution
(∥ (fetch url1) (fetch url2) (query db))

;; Pattern matching
(~ value
  0 "zero"
  1 "one"
  _ "other")

;; Proof assertions
(⊢ (!= divisor 0))    ;; verified at runtime

;; Sequences with bindings
(>>
  (compute) → #x
  (transform #x) → #y
  (output #y))

;; Mutable state
(μ counter 0)
(set! counter (+ (deref counter) 1))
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

## Project Structure

```
tengwar-lang/
├── main.py              # CLI entry point
├── tengwar/
│   ├── __init__.py
│   ├── lexer.py         # Tokenizer
│   ├── parser.py        # AST builder
│   ├── ast_nodes.py     # AST node definitions
│   ├── interpreter.py   # Tree-walking evaluator
│   ├── repl.py          # Interactive REPL
│   └── errors.py        # Error types
├── examples/
│   ├── hello.tw         # Hello world
│   ├── features.tw      # Feature showcase
│   ├── fizzbuzz.tw      # FizzBuzz
│   ├── quicksort.tw     # Quicksort
│   └── pipeline.tw      # Data pipeline
├── tests/
│   └── test_all.py      # Test suite (81 tests)
├── website/
│   └── index.html       # Landing page
├── SPEC.md              # Language specification
└── README.md
```

## CLI Usage

```bash
python3 main.py                    # Start REPL
python3 main.py <file.tw>          # Execute file
python3 main.py --lex <file.tw>    # Show token stream
python3 main.py --ast <file.tw>    # Show AST
python3 main.py --trace <file.tw>  # Execute with trace
python3 main.py --version          # Show version
```

## REPL Commands

```
λ> :h         Help
λ> :env       Show bindings
λ> :trace     Toggle trace
λ> :reset     Reset environment
λ> :load f    Load file
λ> :q         Quit
```

## Tests

```bash
python3 tests/test_all.py
```

81 tests covering literals, arithmetic, comparison, logic, strings, bindings, lambdas, conditionals, recursion, vectors, tuples, sequences, parallelism, pattern matching, mutable state, proofs, higher-order functions, type checks, and ASCII fallbacks.

## Roadmap

- **v0.2** — Full dependent type system
- **v0.3** — Typed effect system
- **v0.4** — Binary AST format (eliminate text overhead)
- **v0.5** — LLVM/WASM backend
- **v0.6** — Distributed agent coordination primitives
- **v0.7** — Formal verification engine
- **v1.0** — Production release

## License

MIT

---

*Built for machine intelligence. Not for human eyes.*
