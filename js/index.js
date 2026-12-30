import { readFileSync } from "node:fs";
import { connect } from "./core.js";
import { tools } from "./tools.js";
const call = connect(new WebAssembly.Module(readFileSync(new URL("./tengwar.wasm", import.meta.url))));
export const run = (code, options = {}) => call({ op: "run", timeout: 10, ...options, code });
export const check = (code, options = {}) => call({ op: "check", timeout: 10, ...options, code });
export const fix = (code) => call({ op: "fix", code });
export const learn = () => call({ op: "learn" }).text;
/** Answer a tool call made by a model. */
export const answer = (name, args) => (name === "tengwar_check" ? check(args.code) : run(args.code, { stdin: args.stdin ?? "" }));
export { tools };
