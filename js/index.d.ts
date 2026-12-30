export interface Diagnostic {
  code: string;
  severity: "error" | "warning";
  message: string;
  line: number;
  column: number;
  end_line: number;
  end_column: number;
  source: string;
  help?: string;
  fix?: { start: { line: number; column: number }; end: { line: number; column: number }; text: string }[];
}
export interface RunResult {
  ok: boolean;
  exit_code: number;
  stdout: string;
  error?: { type: string; message: string; line?: number; source?: string; left?: string; right?: string; trace?: { function: string; line: number; variables: Record<string, string> }[] };
  diagnostics?: Diagnostic[];
  ms?: number;
}
export interface CheckResult {
  ok: boolean;
  diagnostics: Diagnostic[];
  tested?: { examples: number; tests: number; functions: number; random_inputs: number; skipped: string[] };
  functions: { signature: string; effects?: string[] }[];
  needs: string[];
}
export interface FixResult {
  ok: boolean;
  code: string;
  changes: { line: number; problem: string; change: string }[];
  diagnostics: Diagnostic[];
}
export interface RunOptions {
  stdin?: string;
  /** Seconds. */
  timeout?: number;
  memory_mb?: number;
  args?: string[];
}
type Maybe<T> = T | Promise<T>;
/** Results come at once in Node, and as promises in browsers. `await` works for both. */
export function run(code: string, options?: RunOptions): Maybe<RunResult>;
export function check(code: string, options?: { tests?: boolean; timeout?: number }): Maybe<CheckResult>;
export function fix(code: string): Maybe<FixResult>;
export function learn(): Maybe<string>;
export function answer(name: string, args: { code: string; stdin?: string }): Maybe<RunResult | CheckResult>;
export const tools: { name: string; description: string; parameters: object }[];
