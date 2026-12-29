use std::rc::Rc;
use tengwar::*;
fn main() {
    let p = std::env::args().nth(1).expect("file");
    let src = std::fs::read_to_string(&p).unwrap();
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let (m, mut d) = resolve::build(&src);
            let cs = classes::Classes::build(&m, &mut d);
            for x in &d {
                let (l, c) = ast::line_col(&src, x.span.s);
                eprintln!("{l}:{c} {} {} {:?}", x.code, x.msg, x.hint);
            }
            if d.iter().any(|d| d.sev == ast::Sev::Error) {
                std::process::exit(2)
            }
            let mut i = interp::Interp::new(Rc::new(m), Rc::new(cs));
            let r = i.run_main();
            host::with(|h| h.flush());
            match r {
                Ok(()) => {}
                Err(interp::Stop::Exit(c)) => std::process::exit(c),
                Err(interp::Stop::Exc(e)) => {
                    let (n, m) = i.exc_text(&e.obj);
                    for t in &e.trace {
                        let (l, _) = ast::line_col(&src, t.span.s);
                        eprintln!("  line {l} in {}: {}", t.func, t.locals.iter().map(|(a, b)| format!("{a}={b}")).collect::<Vec<_>>().join(" "));
                    }
                    eprintln!("{n}: {m}");
                    std::process::exit(1)
                }
                _ => std::process::exit(3),
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
