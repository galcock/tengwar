// Ready-made tool definitions for models that call functions (JSON Schema parameters).
const code = { type: "string", description: "The whole program, as ordinary Python 3 source" };
export const tools = [
  {
    name: "tengwar_run",
    description:
      "Run a program and return what it prints. Write ordinary Python 3 (most of the standard library, no pip packages). No network, files or environment. Use it to compute something exactly instead of working it out by hand.",
    parameters: {
      type: "object",
      properties: { code, stdin: { type: "string", description: "Text for input()" } },
      required: ["code"],
    },
  },
  {
    name: "tengwar_check",
    description:
      "Find type errors without running the program, then run its >>> examples and test_ functions and try each function on random inputs. Reports the smallest input that breaks something.",
    parameters: { type: "object", properties: { code }, required: ["code"] },
  },
];
