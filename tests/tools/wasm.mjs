// Runs programs through the WebAssembly build and compares the output with CPython.
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { connect } from "../../js/core.js";
const at = new URL("../../target/wasm32-unknown-unknown/wasm/tengwar.wasm", import.meta.url);
const call = connect(new WebAssembly.Module(readFileSync(at)));
let same = 0;
const files = process.argv.slice(2);
for (const f of files) {
  const want = spawnSync("python3", [f], { encoding: "utf8", input: "" }).stdout;
  const r = call({ op: "run", code: readFileSync(f, "utf8"), timeout: 60 });
  if (r.stdout === want) same++;
  else console.log("DIFF", f, JSON.stringify(r.error ?? r.diagnostics ?? "").slice(0, 200));
}
console.log(`${same}/${files.length} identical to CPython`);
