# tengwar-lang

Run, check and fix model-written Python in a WebAssembly sandbox. No dependencies, no network, no file access. This is [Tengwar](https://www.tengwar.ai), the programming language for AI, for JavaScript.

```bash
npm install https://www.tengwar.ai/tengwar-lang-1.0.0.tgz
```

```js
import { run, check, fix } from "tengwar-lang";

(await run("print(6 * 7)")).stdout; // "42\n"

const { diagnostics } = await check("def half(n: int) -> int:\n    return n / 2\n");
diagnostics[0].message; // "`half` is declared to return int but returns float"

(await fix("x = null\n")).code; // "x = None\n"
```

`check` works out all types, runs the examples and tests in the program, and tries every function on 200 random inputs.

## Tools for a model

```js
import { tools, answer } from "tengwar-lang";

// `tools` are definitions with JSON Schema parameters. Give them to your model, then for each call it makes:
const result = await answer(call.name, call.arguments);
```

Works in Node 18 and later, Deno and browsers. Programs are interpreted here. `pip install tengwar` compiles them to machine code.

`run` and `check` block the thread until they finish, so in a browser call them from a worker.

[Documentation](https://www.tengwar.ai/docs/javascript) · [Playground](https://www.tengwar.ai/playground) · MIT license
