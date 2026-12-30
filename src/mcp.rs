//! A Model Context Protocol server on standard input and output. Speaks both the current
//! stateless protocol and the older one that opens with `initialize`.
use crate::api::CARD;
use crate::js::{obj, parse, Js};
#[cfg(not(target_arch = "wasm32"))]
use std::io::{BufRead, Write};
#[cfg(not(target_arch = "wasm32"))]
use std::process::{Command, Stdio};

const NOW: &str = "2026-07-28";
const OLD: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
const VERSION: &str = env!("CARGO_PKG_VERSION");
pub const ABOUT: &str = "Runs and checks programs in Tengwar: Python syntax, type-checked before it runs, sandboxed. Use tengwar_run to compute something exactly instead of working it out by hand. Use tengwar_check before relying on \
a program: it finds type errors, runs the examples and tests in the code, and tries functions on random inputs.";

fn schema(props: Vec<(&str, &str, &str)>, req: &[&str]) -> Js {
    let p = props.into_iter().map(|(n, t, d)| (n.to_string(), obj([("type", t.into()), ("description", d.into())]))).collect();
    obj([
        ("type", "object".into()),
        ("properties", Js::O(p)),
        ("required", Js::A(req.iter().map(|r| (*r).into()).collect())),
        ("additionalProperties", false.into()),
    ])
}
const CODE: (&str, &str, &str) = ("code", "string", "The whole program, as ordinary Python 3 source");

pub fn tools() -> Js {
    let tool = |name: &str, title: &str, about: &str, input: Js| {
        obj([
            ("name", name.into()),
            ("title", title.into()),
            ("description", about.into()),
            ("inputSchema", input),
            (
                "annotations",
                obj([("readOnlyHint", true.into()), ("destructiveHint", false.into()), ("idempotentHint", true.into()), ("openWorldHint", false.into())]),
            ),
        ])
    };
    Js::A(vec![
        tool(
            "tengwar_run",
            "Run a program",
            "Run a program and return what it prints. Write ordinary Python 3 (most of the standard library, no pip packages). No network, files or environment. On failure you get the line, the values of the variables there, \
             and fixes where they are known.",
            schema(
                vec![CODE, ("stdin", "string", "Text for input() and sys.stdin"), ("timeout", "number", "Seconds before it is stopped")],
                &["code"],
            ),
        ),
        tool(
            "tengwar_check",
            "Check and test a program",
            "Find type errors without running the program, then run the >>> examples in its docstrings and its test_ functions, and try \
             each typed function on 200 random inputs. Leading asserts in a function say which inputs it accepts; its other asserts \
             must hold for all of them. Reports the smallest input that breaks something.",
            schema(vec![CODE], &["code"]),
        ),
        tool(
            "tengwar_fix",
            "Fix a program",
            "Repair slips that have one obvious repair (syntax from other languages, missing imports, misspelled names) and return the \
             corrected code with what is still wrong.",
            schema(vec![CODE], &["code"]),
        ),
        tool("tengwar_learn", "Read the language card", "The whole language on one page: what works, what does not, and how to write tests.", schema(vec![], &[])),
    ])
}

/// Run a request in a process of its own, so nothing a program does can hurt the server.
#[cfg(not(target_arch = "wasm32"))]
fn worker(q: &Js) -> String {
    let go = || -> std::io::Result<String> {
        let mut c = Command::new(std::env::current_exe()?).arg("worker").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()?;
        c.stdin.take().unwrap().write_all(q.to_string().as_bytes())?;
        let o = c.wait_with_output()?;
        let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
        if s.is_empty() {
            return Err(std::io::Error::other("the program crashed"));
        }
        Ok(s)
    };
    go().unwrap_or_else(|e| {
        obj([("ok", false.into()), ("error", obj([("type", "InternalError".into()), ("message", e.to_string().into())]))]).to_string()
    })
}

/// The result of a tool call, or an error message. `work` runs one request.
pub fn call(name: &str, args: &Js, work: &dyn Fn(&Js) -> String) -> Result<Js, String> {
    let op = match name {
        "tengwar_run" => "run",
        "tengwar_check" => "check",
        "tengwar_fix" => "fix",
        "tengwar_learn" => {
            return Ok(obj([("content", Js::A(vec![obj([("type", "text".into()), ("text", CARD.into())])])), ("isError", false.into())]))
        }
        n => return Err(format!("Unknown tool: {n}")),
    };
    let text = |s: String, bad: bool| Ok(obj([("content", Js::A(vec![obj([("type", "text".into()), ("text", s.into())])])), ("isError", bad.into())]));
    let Some(code) = args.get("code").str() else { return text("`code` is missing: pass the program text".into(), true) };
    let mut q = obj([("op", op.into()), ("code", code.into())]);
    if op == "run" {
        q.put("timeout", Js::F(args.get("timeout").num().unwrap_or(10.0).clamp(0.1, 60.0)));
        if let Some(s) = args.get("stdin").str() {
            q.put("stdin", s.into());
        }
    }
    let out = work(&q);
    let r = parse(&out).unwrap_or(Js::Null);
    text(out, op == "run" && *r.get("ok") != Js::B(true))
}

/// Answer one message; notifications get no answer.
pub fn answer(m: &Js, work: &dyn Fn(&Js) -> String) -> Option<Js> {
    let id = m.get("id").clone();
    let method = m.get("method").str()?.to_string();
    if id == Js::Null {
        return None;
    }
    let p = m.get("params");
    let asked = p.get("_meta").get("io.modelcontextprotocol/protocolVersion").str();
    let info = || obj([("name", "tengwar".into()), ("title", "Tengwar".into()), ("version", VERSION.into()), ("websiteUrl", "https://www.tengwar.ai".into())]);
    let fail = |c: i64, m: String, data: Option<Js>| {
        let mut e = obj([("code", Js::I(c)), ("message", m.into())]);
        if let Some(d) = data {
            e.put("data", d);
        }
        Some(obj([("jsonrpc", "2.0".into()), ("id", id.clone()), ("error", e)]))
    };
    if let Some(v) = asked.filter(|v| *v != NOW) {
        let d = obj([("supported", Js::A(vec![NOW.into()])), ("requested", v.into())]);
        return fail(-32022, "Unsupported protocol version".into(), Some(d));
    }
    let can = || obj([("tools", obj([]))]);
    let mut r = match &*method {
        "initialize" => {
            let v = p.get("protocolVersion").str().filter(|v| OLD.contains(v)).unwrap_or(OLD[0]);
            obj([("protocolVersion", v.into()), ("capabilities", can()), ("serverInfo", info()), ("instructions", ABOUT.into())])
        }
        "server/discover" => obj([
            ("supportedVersions", Js::A(vec![NOW.into()])),
            ("capabilities", can()),
            ("instructions", ABOUT.into()),
            ("ttlMs", Js::I(3_600_000)),
            ("cacheScope", "public".into()),
        ]),
        "ping" => obj([]),
        "tools/list" => {
            let mut o = obj([("tools", tools())]);
            if asked.is_some() {
                o.put("ttlMs", Js::I(3_600_000));
                o.put("cacheScope", "public".into());
            }
            o
        }
        "tools/call" => match call(p.get("name").str().unwrap_or(""), p.get("arguments"), work) {
            Ok(r) => r,
            Err(e) => return fail(-32602, e, None),
        },
        m => return fail(-32601, format!("Method not found: {m}"), None),
    };
    if asked.is_some() {
        r.put("resultType", "complete".into());
        r.put("_meta", obj([("io.modelcontextprotocol/serverInfo", info())]));
    }
    Some(obj([("jsonrpc", "2.0".into()), ("id", id), ("result", r)]))
}

#[cfg(not(target_arch = "wasm32"))]
pub fn serve() -> i32 {
    let out = std::sync::Arc::new(std::sync::Mutex::new(std::io::stdout()));
    let mut busy = vec![];
    for l in std::io::stdin().lock().lines() {
        let Ok(l) = l else { break };
        if l.trim().is_empty() {
            continue;
        }
        let out = out.clone();
        let send = move |s: String| {
            let mut o = out.lock().unwrap();
            let _ = writeln!(o, "{s}");
            let _ = o.flush();
        };
        match parse(&l) {
            Err(e) => send(format!("{{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{{\"code\":-32700,\"message\":{}}}}}", Js::from(format!("Parse error: {e}")))),
            // A long program must not hold up other requests.
            Ok(m) if m.get("method").str() == Some("tools/call") => {
                busy.retain(|t: &std::thread::JoinHandle<()>| !t.is_finished());
                busy.push(std::thread::spawn(move || {
                    if let Some(r) = answer(&m, &worker) {
                        send(r.to_string())
                    }
                }))
            }
            Ok(m) => {
                if let Some(r) = answer(&m, &worker) {
                    send(r.to_string())
                }
            }
        }
    }
    busy.into_iter().for_each(|t| {
        let _ = t.join();
    });
    0
}
