// Talks to the WebAssembly build of Tengwar.
const enc = new TextEncoder();
const dec = new TextDecoder();

export function connect(module) {
  let ex;
  const start = () => {
    ex = new WebAssembly.Instance(module, {
      env: { now: () => performance.now(), wall: () => Date.now() },
    }).exports;
  };
  start();
  return function call(request) {
    const text = JSON.stringify(request);
    try {
      const b = enc.encode(text);
      const at = ex.tw_in(b.length); // may move the memory
      new Uint8Array(ex.memory.buffer, at, b.length).set(b);
      const n = ex.tw_call();
      const out = JSON.parse(dec.decode(new Uint8Array(ex.memory.buffer, ex.tw_out(), n)));
      // Memory never shrinks, so begin afresh after a big program.
      if (ex.memory.buffer.byteLength > 1 << 27) start();
      return out;
    } catch (e) {
      start();
      if (!(e instanceof WebAssembly.RuntimeError || e instanceof RangeError)) throw e;
      const deep = e instanceof RangeError || /stack/i.test(String(e));
      return {
        ok: false,
        exit_code: 1,
        stdout: "",
        error: deep
          ? { type: "RecursionError", message: "maximum recursion depth exceeded" }
          : { type: "MemoryError", message: "the program ran out of memory" },
      };
    }
  };
}
