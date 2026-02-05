# TENGWAR Language Specification v0.1.0

## The AI-Native Programming Language

TENGWAR is the first programming language designed exclusively for artificial intelligence. Every design decision optimizes for machine cognition: minimal token cost, zero ambiguity, canonical representations, proof-carrying types, and first-class parallelism.

---

## 1. Design Principles

1. **Minimize Token Cost** — LLMs pay per token. Every construct uses the fewest possible tokens.
2. **Zero Ambiguity** — One canonical representation per program. No stylistic variation.
3. **Source = AST** — The written form is the abstract syntax tree. No lossy parsing step.
4. **Content-Addressable** — Every definition identified by a hash of its content.
5. **Proof-Carrying** — Types carry proofs. Correctness is verified at write time.
6. **Effects Tracked** — Side effects are part of the type system.
7. **Parallelism is Primitive** — Not bolted on. First-class.

---

## 2. Lexical Structure

### 2.1 Whitespace
Spaces, tabs, newlines, and carriage returns are whitespace. Whitespace separates tokens but carries no semantic meaning.

### 2.2 Comments
```
;; This is a comment (single line)
; This is also a comment
```

### 2.3 Literals

| Type    | Examples               |
|---------|------------------------|
| Integer | `42`, `-7`, `0`        |
| Float   | `3.14`, `-0.5`, `1e10` |
| String  | `"hello"`, `"a\nb"`    |
| Boolean | `true`, `false`        |
| Unit    | `∅` or `()`            |

### 2.4 Identifiers

| Form   | Syntax  | Example  | Purpose                     |
|--------|---------|----------|-----------------------------|
| Symbol | `name`  | `foo`    | Local binding               |
| Hash   | `#id`   | `#a3f`   | Content-addressed parameter |
| Addr   | `@id`   | `@e4c2`  | Content-addressed reference |

### 2.5 Operators (Unicode Primary, ASCII Fallback)

| Unicode | ASCII  | Meaning             |
|---------|--------|---------------------|
| `λ`     | `\`    | Function definition |
| `→`     | `->`   | Binding / arrow     |
| `?`     |        | Conditional         |
| `~`     |        | Pattern match       |
| `>>`    |        | Sequence            |
| `∥`     | `\|\|` | Parallel execution  |
| `□`     |        | Module              |
| `:=`    |        | Define              |
| `↺`     |        | Recursion point     |
| `τ`     |        | Type annotation     |
| `⊢`     | `\|-`  | Proof assertion     |
| `⊕`     | `+>`   | Effect declaration  |
| `μ`     |        | Mutable state       |
| `⟨⟩`    | `<\| \|>` | Tuple            |
| `⟦⟧`    | `[\| \|]` | Vector           |

### 2.6 Arithmetic & Comparison Operators
`+`, `-`, `*`, `/`, `%`, `=`, `!=`, `<`, `>`, `<=`, `>=`, `&`, `|`, `!`

---

## 3. Syntax

TENGWAR uses **strict prefix notation** with explicit structure. Every compound expression is parenthesized.

### 3.1 Grammar (EBNF)

```ebnf
program    = { expression } ;
expression = atom | list | tuple | vector | bind_expr ;
atom       = INT | FLOAT | STRING | BOOL | UNIT | SYMBOL | HASH_ID | ADDR_REF ;
list       = "(" head { expression } ")" ;
tuple      = "⟨" { expression } "⟩" ;
vector     = "⟦" { expression } "⟧" ;
bind_expr  = expression "→" identifier ;

head       = "λ" | "?" | "~" | ">>" | "∥" | "□" | ":=" | "↺"
           | "⊢" | "⊕" | "μ" | operator | expression ;
operator   = "+" | "-" | "*" | "/" | "%" | "=" | "!=" | "<" | ">"
           | "<=" | ">=" | "&" | "|" | "!" ;
identifier = SYMBOL | HASH_ID | ADDR_REF ;
```

---

## 4. Core Forms

### 4.1 Lambda (Function Definition)
```
(λ param1 param2 ... body)
```
Creates a closure capturing the lexical environment.

```
(λ #x #y (+ #x #y))                    ;; two-arg function
(λ #x (λ #y (+ #x #y)))                ;; curried form
(λ #n τ(→ Int Int) (* #n 2))           ;; with type annotation
```

### 4.2 Binding
```
expression → identifier
```
Binds the result of an expression to a name.

```
(+ 1 2) → #sum                         ;; bind to hash id
(* 6 7) → result                        ;; bind to symbol
⟨1 2⟩ → ⟨#a #b⟩                         ;; destructuring bind
```

### 4.3 Define
```
(:= name value)
```
Top-level or local named definition.

```
(:= double (λ #n (* #n 2)))
(:= pi 3.14159)
```

### 4.4 Conditional
```
(? condition then-expr else-expr)
```
Evaluates condition; if truthy, evaluates then-expr, otherwise else-expr.

```
(? (> #x 0) "positive" "non-positive")
```

### 4.5 Pattern Match
```
(~ expr pattern1 result1 pattern2 result2 ...)
```
Matches a value against patterns. Supports literals, wildcards (`_`), and variable binding.

```
(~ #val
  0 "zero"
  1 "one"
  _ "other")
```

### 4.6 Sequence
```
(>> expr1 expr2 ... exprN)
```
Evaluates expressions in order. Returns the last result. Supports intermediate bindings.

```
(>>
  (compute-x) → #x
  (compute-y #x) → #y
  (+ #x #y))
```

### 4.7 Parallel
```
(∥ expr1 expr2 ... exprN)
```
Evaluates all expressions in parallel. Returns a tuple of results.

```
(∥ (fetch url1) (fetch url2) (query db)) → ⟨#r1 #r2 #r3⟩
```

### 4.8 Recursion
```
(↺ name body)
```
Creates a recursive binding. The `name` is available inside `body`.

```
(↺ factorial (λ #n
  (? (<= #n 1) 1 (* #n (factorial (- #n 1))))))
```

### 4.9 Module
```
(□ name? ...definitions)
```
Groups definitions into a module.

```
(□ math
  (:= square (λ #x (* #x #x)))
  (:= cube (λ #x (* #x #x #x))))
```

### 4.10 Proof Assertion
```
(⊢ assertion)
```
Checks that the assertion is truthy at evaluation time. Raises `ProofError` if false.

```
(⊢ (!= divisor 0))     ;; verify before dividing
(⊢ (> (len data) 0))   ;; verify non-empty
```

### 4.11 Mutable State
```
(μ name initial-value)
```
Creates a mutable cell. Use `deref` to read and `set!` to write.

```
(μ counter 0)
(set! counter (+ (deref counter) 1))
```

---

## 5. Collections

### 5.1 Tuples
Fixed-size, heterogeneous collection.
```
⟨1 "hello" true⟩
```
Access with `fst`, `snd`, `nth`.

### 5.2 Vectors
Variable-size, homogeneous sequence.
```
⟦1 2 3 4 5⟧
```
Rich standard library: `map`, `filter`, `reduce`, `sort`, `zip`, etc.

---

## 6. Standard Library

### I/O
`print`, `println`, `input`

### Type Checks
`int?`, `float?`, `str?`, `bool?`, `unit?`, `vec?`, `tuple?`, `fn?`

### Type Conversion
`to-int`, `to-float`, `to-str`, `str`, `repr`

### Math
`abs`, `min`, `max`, `pow`, `sqrt`, `mod`

### Strings
`len`, `concat`, `substr`, `split`, `join`, `upper`, `lower`, `trim`, `contains`, `replace`

### Vectors
`vec`, `push`, `pop`, `get`, `set-at`, `slice`, `map`, `filter`, `reduce`, `range`, `reverse`, `sort`, `flatten`, `zip`, `enumerate`, `head`, `tail`, `empty?`

### Tuples
`tuple`, `fst`, `snd`, `nth`

### Functional
`compose`, `apply`, `identity`

### Mutable State
`deref`, `set!`

### Error Handling
`err`, `try`

### Content Addressing
`hash`

---

## 7. Content Addressing

Every definition can be stored at a content-derived address:

```
(λ #x (* #x #x)) → @sq.a4f2
```

The address `@sq.a4f2` is a permanent, immutable reference to this exact definition. References never break. No versioning conflicts.

---

## 8. File Extension

`.tw`

---

## 9. Execution

```bash
# REPL
python3 main.py

# Execute file
python3 main.py program.tw

# Debug: show tokens
python3 main.py --lex program.tw

# Debug: show AST
python3 main.py --ast program.tw

# Execute with trace
python3 main.py --trace program.tw
```

---

## 10. Future Roadmap

- **v0.2**: Full dependent type system with compile-time verification
- **v0.3**: Effect system with typed effects
- **v0.4**: Binary AST serialization format (eliminate text overhead entirely)
- **v0.5**: LLVM/WASM compilation backend
- **v0.6**: Network primitives for distributed AI agent coordination
- **v0.7**: Formal verification engine
- **v1.0**: Production release
