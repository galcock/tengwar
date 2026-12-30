// For browsers and bundlers: compile the WebAssembly once, then use it.
import { connect } from "./core.js";
import { tools } from "./tools.js";
let ready;
const get = () => (ready ??= WebAssembly.compileStreaming(fetch(new URL("./tengwar.wasm", import.meta.url))).then(connect));
export const run = async (code, options = {}) => (await get())({ op: "run", timeout: 10, ...options, code });
export const check = async (code, options = {}) => (await get())({ op: "check", timeout: 10, ...options, code });
export const fix = async (code) => (await get())({ op: "fix", code });
export const learn = async () => (await get())({ op: "learn" }).text;
export const answer = (name, args) => (name === "tengwar_check" ? check(args.code) : run(args.code, { stdin: args.stdin ?? "" }));
export { tools };
