//! Turns checked programs into machine code and runs them.
use crate::gc::{self, cx, class_of, P};
use crate::ir::*;
use crate::rt;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::types::{F64, I32, I64};
use cranelift_codegen::ir::{
    AbiParam, AliasRegion, AliasRegionData, Block, BlockArg, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind, TrapCode, Type,
    Value,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::Configurable;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

#[derive(Debug, PartialEq)]
pub enum Outcome {
    Done,
    Exit(i32),
    /// The reference engine has to run this program from the start.
    Again,
    OutOfMemory,
    /// Told to stop.
    Halted,
}

fn ty(r: Rep) -> Type {
    if r == Rep::F {
        F64
    } else {
        I64
    }
}

struct LoopC {
    id: u32,
    next: Block,
    exit: Block,
    depth: usize,
}

struct Shared<'p> {
    prog: &'p Program,
    rts: HashMap<&'static str, rt::RtFn>,
    quiet: HashSet<&'static str>,
    ids: Vec<FuncId>,
    strs: HashMap<Rc<str>, P>,
    /// Closures without captures exist once. Their code address is filled in at the end.
    lone: HashMap<u32, *mut i64>,
    covered: Vec<bool>,
    cc: CallConv,
    /// Look at the stop flag in every loop and call.
    poll: bool,
}

struct Cg<'a, 'p> {
    b: FunctionBuilder<'a>,
    m: &'a mut JITModule,
    s: &'a mut Shared<'p>,
    f: &'p FnIr,
    vars: Vec<Variable>,
    handlers: Vec<Block>,
    loops: Vec<LoopC>,
    deopt: Option<Block>,
    halt: Option<Block>,
    bail: Option<Block>,
    covered: bool,
    hdr: AliasRegion,
    data: AliasRegion,
    ctx: AliasRegion,
    /// The current block already ended.
    ended: bool,
}

impl<'a, 'p> Cg<'a, 'p> {
    fn c(&mut self, i: i64) -> Value {
        self.b.ins().iconst(I64, i)
    }
    fn mem(&self, r: AliasRegion) -> MemFlagsData {
        MemFlagsData::trusted().with_alias_region(Some(r))
    }
    fn ld(&mut self, r: AliasRegion, t: Type, p: Value, o: i32) -> Value {
        let m = self.mem(r);
        self.b.ins().load(t, m, p, o)
    }
    fn st(&mut self, r: AliasRegion, v: Value, p: Value, o: i32) {
        let m = self.mem(r);
        self.b.ins().store(m, v, p, o);
    }
    fn fit(&mut self, v: Value, t: Type) -> Value {
        if self.b.func.dfg.value_type(v) == t {
            v
        } else {
            self.b.ins().bitcast(t, MemFlagsData::new(), v)
        }
    }
    fn block(&mut self) -> Block {
        self.b.create_block()
    }
    fn go(&mut self, b: Block) {
        self.b.switch_to_block(b);
        self.ended = false;
    }
    fn jump(&mut self, b: Block, a: &[Value]) {
        let a: Vec<BlockArg> = a.iter().map(|v| BlockArg::Value(*v)).collect();
        self.b.ins().jump(b, &a);
        self.end();
    }
    /// Whatever follows in this block cannot be reached, but still needs a home.
    fn end(&mut self) {
        let b = self.block();
        self.b.switch_to_block(b);
        self.ended = true;
    }
    fn brif(&mut self, c: Value, t: Block, f: Block) {
        self.b.ins().brif(c, t, &[], f, &[]);
    }
    fn deopt(&mut self) -> Block {
        if let Some(b) = self.deopt {
            return b;
        }
        let b = self.block();
        self.b.set_cold_block(b);
        self.deopt = Some(b);
        b
    }
    /// Leave for the reference engine if `c` holds.
    fn deopt_if(&mut self, c: Value) {
        let (d, k) = (self.deopt(), self.block());
        self.brif(c, d, k);
        self.go(k);
    }
    /// If `c` holds, call something that raises.
    fn fail_if(&mut self, c: Value, name: &'static str, a: &[Value]) {
        let (d, k) = (self.block(), self.block());
        self.b.set_cold_block(d);
        self.brif(c, d, k);
        self.go(d);
        self.raw_call(name, a);
        self.unwind();
        self.go(k);
    }
    /// An exception is set: go where it is handled.
    fn unwind(&mut self) {
        if !self.guarded() {
            self.b.ins().trap(TrapCode::unwrap_user(1));
            return self.end();
        }
        let t = self.target();
        self.jump(t, &[]);
    }
    fn guarded(&self) -> bool {
        self.covered || !self.handlers.is_empty()
    }
    fn target(&mut self) -> Block {
        if let Some(h) = self.handlers.last() {
            return *h;
        }
        if self.bail.is_none() {
            let b = self.block();
            self.b.set_cold_block(b);
            self.bail = Some(b);
        }
        self.bail.unwrap()
    }
    fn after_call(&mut self) {
        if !self.guarded() {
            return;
        }
        let a = self.c(&raw const cx().exc as i64);
        let e = self.ld(self.ctx, I64, a, 0);
        let (t, k) = (self.target(), self.block());
        self.brif(e, t, k);
        self.go(k);
    }
    fn tries(&mut self, n: i64) {
        if n != 0 {
            let a = self.c(&raw const cx().tries as i64);
            let v = self.ld(self.ctx, I64, a, 0);
            let v = self.b.ins().iadd_imm_s(v, n);
            self.st(self.ctx, v, a, 0);
        }
    }
    fn raw_call(&mut self, name: &'static str, a: &[Value]) -> Value {
        let Some(r) = self.s.rts.get(name) else { panic!("runtime function {name} is missing") };
        let mut sig = Signature::new(self.s.cc);
        sig.params.extend(r.args.iter().map(|r| AbiParam::new(ty(*r))));
        if r.ret != Rep::V {
            sig.returns.push(AbiParam::new(ty(r.ret)));
        }
        assert_eq!(r.args.len(), a.len(), "{name}");
        let (addr, tys, ret) = (r.addr as i64, r.args.clone(), r.ret);
        let a: Vec<Value> = a.iter().zip(tys).map(|(v, r)| self.fit(*v, ty(r))).collect();
        let sig = self.b.import_signature(sig);
        let f = self.c(addr);
        let i = self.b.ins().call_indirect(sig, f, &a);
        if ret == Rep::V {
            self.c(0)
        } else {
            self.b.inst_results(i)[0]
        }
    }
    fn call_rt(&mut self, name: &'static str, a: &[Value]) -> Value {
        let v = self.raw_call(name, a);
        if matches!(name, "raise" | "fail" | "exit" | "deopt") {
            self.unwind();
            return self.c(0);
        }
        if !self.s.quiet.contains(name) {
            self.after_call();
        }
        v
    }

    /// An operand as a float, or as an integer, however it is stored.
    fn ef(&mut self, e: &E) -> Value {
        let v = self.e(e);
        self.fit(v, F64)
    }
    fn ei(&mut self, e: &E) -> Value {
        let v = self.e(e);
        self.fit(v, I64)
    }

    // ------------------------------------------------------------ expressions

    fn es(&mut self, v: &[E]) -> Vec<Value> {
        v.iter().map(|e| self.e(e)).collect()
    }
    fn text(&mut self, s: &Rc<str>) -> Value {
        let p = match self.s.strs.get(s) {
            Some(p) => *p,
            None => {
                let p = if s.len() == 1 { cx().chars[s.as_bytes()[0] as usize] } else { gc::perm_str(s) };
                self.s.strs.insert(s.clone(), p);
                p
            }
        };
        self.c(p as i64)
    }
    /// Room for an object, header written.
    fn alloc(&mut self, n: usize, tid: u32) -> Value {
        let size = 8 + 8 * n;
        if size > gc::MAX_SMALL {
            let (a, b) = (self.c(size as i64), self.c(tid as i64));
            return self.raw_call("alloc", &[a, b]);
        }
        let (c, sz) = class_of(size);
        let a = self.c(&raw const cx().run[c] as i64);
        let cur = self.ld(self.ctx, I64, a, 0);
        let end = self.ld(self.ctx, I64, a, 8);
        let n = self.b.ins().iadd_imm_s(cur, sz as i64);
        let (slow, fast, done) = (self.block(), self.block(), self.block());
        self.b.set_cold_block(slow);
        let p = self.b.append_block_param(done, I64);
        let full = self.b.ins().icmp(IntCC::UnsignedGreaterThan, n, end);
        self.brif(full, slow, fast);
        self.go(fast);
        self.st(self.ctx, n, a, 0);
        let h = self.c(tid as i64);
        self.st(self.hdr, h, cur, 0);
        self.jump(done, &[cur]);
        self.go(slow);
        let v = [self.c(c as i64), self.c(sz as i64), self.c(tid as i64)];
        let q = self.raw_call("alloc_slow", &v);
        self.jump(done, &[q]);
        self.go(done);
        p
    }
    fn overflow(&mut self, r: (Value, Value)) -> Value {
        self.deopt_if(r.1);
        r.0
    }
    fn index(&mut self, l: Value, i: Value, nonneg: bool, what: &'static str) -> Value {
        let n = self.ld(self.hdr, I64, l, 16);
        let i = if nonneg { i } else { self.wrap(i, n) };
        let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, n);
        self.fail_if(bad, what, &[l]);
        i
    }
    fn wrap(&mut self, i: Value, n: Value) -> Value {
        let j = self.b.ins().iadd(i, n);
        let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, i, 0);
        self.b.ins().select(neg, j, i)
    }
    fn slot(&mut self, l: Value, i: Value) -> Value {
        let d = self.ld(self.hdr, I64, l, 8);
        let o = self.b.ins().ishl_imm_s(i, 3);
        self.b.ins().iadd(d, o)
    }
    fn floor_div(&mut self, a: Value, b: Value, k: Option<i64>, m: bool) -> Value {
        if let Some(k) = k.filter(|k| *k > 0 && k.count_ones() == 1) {
            return if m { self.b.ins().band_imm_s(a, k - 1) } else { self.b.ins().sshr_imm_s(a, k.trailing_zeros() as i64) };
        }
        if k.is_none_or(|k| k == 0) {
            let z = self.b.ins().icmp_imm_s(IntCC::Equal, b, 0);
            self.fail_if(z, "zero_div", &[]);
        }
        let q = self.b.ins().sdiv(a, b);
        let p = self.b.ins().imul(q, b);
        let r = self.b.ins().isub(a, p);
        // All ones when the truncated result has to move down by one.
        let fix = if k.is_some_and(|k| k > 0) {
            self.b.ins().sshr_imm_s(r, 63)
        } else {
            let x = self.b.ins().bxor(r, b);
            let s = self.b.ins().sshr_imm_s(x, 63);
            let z = self.b.ins().icmp_imm_s(IntCC::Equal, r, 0);
            let o = self.c(0);
            self.b.ins().select(z, o, s)
        };
        if m {
            let f = self.b.ins().band(fix, b);
            self.b.ins().iadd(r, f)
        } else {
            self.b.ins().iadd(q, fix)
        }
    }
    fn bin(&mut self, op: IOp, x: &E, y: &E) -> Value {
        let k = if let E::I(k) = y { Some(*k) } else { None };
        let a = self.ei(x);
        let b = self.ei(y);
        match op {
            IOp::Add => {
                let r = self.b.ins().sadd_overflow(a, b);
                self.overflow(r)
            }
            IOp::Sub => {
                let r = self.b.ins().ssub_overflow(a, b);
                self.overflow(r)
            }
            IOp::Mul => {
                let r = self.b.ins().smul_overflow(a, b);
                self.overflow(r)
            }
            IOp::AddW => self.b.ins().iadd(a, b),
            IOp::SubW => self.b.ins().isub(a, b),
            IOp::MulW => self.b.ins().imul(a, b),
            IOp::And => self.b.ins().band(a, b),
            IOp::Or => self.b.ins().bor(a, b),
            IOp::Xor => self.b.ins().bxor(a, b),
            IOp::Div => self.floor_div(a, b, k, false),
            IOp::Mod => self.floor_div(a, b, k, true),
            IOp::Shr | IOp::Shl => {
                if k.is_none_or(|k| k < 0) {
                    let n = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, b, 0);
                    self.fail_if(n, "neg_shift", &[]);
                }
                let b = match k {
                    Some(k) => self.c(k.clamp(0, 63)),
                    None => {
                        let m = self.c(63);
                        self.b.ins().smin(b, m)
                    }
                };
                if op == IOp::Shr {
                    return self.b.ins().sshr(a, b);
                }
                let r = self.b.ins().ishl(a, b);
                let q = self.b.ins().sshr(r, b);
                let bad = self.b.ins().icmp(IntCC::NotEqual, q, a);
                self.deopt_if(bad);
                if k.is_none_or(|k| k > 62) {
                    let big = self.b.ins().icmp_imm_s(IntCC::Equal, b, 63);
                    self.deopt_if(big);
                }
                r
            }
        }
    }
    fn icc(c: Cc) -> IntCC {
        match c {
            Cc::Eq => IntCC::Equal,
            Cc::Ne => IntCC::NotEqual,
            Cc::Lt => IntCC::SignedLessThan,
            Cc::Le => IntCC::SignedLessThanOrEqual,
            Cc::Gt => IntCC::SignedGreaterThan,
            Cc::Ge => IntCC::SignedGreaterThanOrEqual,
        }
    }
    fn cmp(&mut self, e: &E) -> Value {
        match e {
            E::CmpI(c, a, b) => {
                let (a, b) = (self.e(a), self.e(b));
                let (a, b) = (self.fit(a, I64), self.fit(b, I64));
                self.b.ins().icmp(Self::icc(*c), a, b)
            }
            E::CmpF(c, a, b) => {
                let (a, b) = (self.e(a), self.e(b));
                let (a, b) = (self.fit(a, F64), self.fit(b, F64));
                let c = match c {
                    Cc::Eq => FloatCC::Equal,
                    Cc::Ne => FloatCC::NotEqual,
                    Cc::Lt => FloatCC::LessThan,
                    Cc::Le => FloatCC::LessThanOrEqual,
                    Cc::Gt => FloatCC::GreaterThan,
                    Cc::Ge => FloatCC::GreaterThanOrEqual,
                };
                self.b.ins().fcmp(c, a, b)
            }
            _ => unreachable!(),
        }
    }
    /// Branch on a condition without materialising it.
    fn br(&mut self, e: &E, t: Block, f: Block) {
        match e {
            E::I(k) => {
                self.b.ins().jump(if *k != 0 { t } else { f }, &[]);
            }
            E::Not(a) => self.br(a, f, t),
            E::CmpI(..) | E::CmpF(..) => {
                let c = self.cmp(e);
                self.brif(c, t, f)
            }
            E::If(c, a, b) => {
                let x = if let E::I(k) = **a { if k != 0 { t } else { f } } else { self.block() };
                let y = if let E::I(k) = **b { if k != 0 { t } else { f } } else { self.block() };
                self.br(c, x, y);
                if !matches!(**a, E::I(_)) {
                    self.go(x);
                    self.br(a, t, f);
                }
                if !matches!(**b, E::I(_)) {
                    self.go(y);
                    self.br(b, t, f);
                }
            }
            E::Block(s, a) => {
                self.stmts(s);
                self.br(a, t, f)
            }
            _ => {
                let v = self.e(e);
                self.brif(v, t, f)
            }
        }
    }
    fn kind(&self, e: &E) -> Type {
        match e {
            E::F(_) | E::BinF(..) | E::NegF(_) | E::AbsF(_) | E::Sqrt(_) | E::I2F(_) | E::I2N(_) | E::ChkN(_) | E::DivII(..) => F64,
            E::L(l) => ty(self.f.locals[*l as usize]),
            E::Load(_, _, r) | E::CallPtr(_, _, r) | E::FromBits(_, r) | E::ListGet(_, _, r, _) | E::ListGetU(_, _, r) => ty(*r),
            E::Rt(n, _) => self.s.rts.get(n).map_or(I64, |r| ty(r.ret)),
            E::Call(i, _) => ty(self.s.prog.fns[*i as usize].ret),
            E::If(_, a, b) => if self.kind(a) == F64 { F64 } else { self.kind(b) },
            E::Block(_, a) => self.kind(a),
            _ => I64,
        }
    }
    fn two(&mut self, c: &E, a: &E, b: &E) -> Value {
        let (x, y, done) = (self.block(), self.block(), self.block());
        // An arm that never finishes adopts the type of the other one.
        let t = if self.kind(a) == F64 { F64 } else { self.kind(b) };
        let p = self.b.append_block_param(done, t);
        self.br(c, x, y);
        for (at, e) in [(x, a), (y, b)] {
            self.go(at);
            let v = self.e(e);
            let v = self.fit(v, t);
            self.jump(done, &[v]);
        }
        self.go(done);
        p
    }
    fn e(&mut self, e: &E) -> Value {
        match e {
            E::I(i) => self.c(*i),
            E::F(f) => self.b.ins().f64const(*f),
            E::S(s) => self.text(s),
            E::Null => self.c(0),
            E::L(l) => self.b.use_var(self.vars[*l as usize]),
            E::G(g) => {
                let a = self.c(unsafe { cx().globals.as_ptr().add(*g as usize) } as i64);
                self.ld(self.ctx, I64, a, 0)
            }
            E::Load(a, o, r) => {
                let p = self.e(a);
                let g = if *o == 0 { self.data } else { self.hdr };
                self.ld(g, ty(*r), p, *o)
            }
            E::Rt(n, a) => self.rt(n, a),
            E::Call(i, a) => {
                let mut v = self.es(a);
                let f = &self.s.prog.fns[*i as usize];
                if f.env.is_some() {
                    v.rotate_right(1);
                }
                let r = self.m.declare_func_in_func(self.s.ids[*i as usize], self.b.func);
                let want: Vec<Type> = {
                    let s = self.b.func.dfg.ext_funcs[r].signature;
                    self.b.func.dfg.signatures[s].params.iter().map(|p| p.value_type).collect()
                };
                assert_eq!(want.len(), v.len(), "{}", f.name);
                let v: Vec<Value> = v.into_iter().zip(want).map(|(v, t)| self.fit(v, t)).collect();
                let i = self.b.ins().call(r, &v);
                let v = self.b.inst_results(i)[0];
                self.after_call();
                v
            }
            E::CallPtr(c, a, r) => {
                let c = self.e(c);
                let mut v = self.es(a);
                v.insert(0, c);
                let mut sig = Signature::new(self.s.cc);
                for x in &v {
                    sig.params.push(AbiParam::new(self.b.func.dfg.value_type(*x)));
                }
                sig.returns.push(AbiParam::new(ty(*r)));
                let sig = self.b.import_signature(sig);
                let f = self.ld(self.hdr, I64, c, 8);
                let i = self.b.ins().call_indirect(sig, f, &v);
                let v = self.b.inst_results(i)[0];
                self.after_call();
                v
            }
            E::BinI(op, a, b) => self.bin(*op, a, b),
            E::MulThen(op, a, b, m) => {
                let (a, b) = (self.ei(a), self.ei(b));
                let k = if let E::I(k) = **m { Some(k) } else { None };
                let m = self.e(m);
                let lo = self.b.ins().imul(a, b);
                if *op == IOp::And && k.is_some_and(|k| k >= 0) {
                    return self.b.ins().band(lo, m);
                }
                let hi = self.b.ins().smulhi(a, b);
                let s = self.b.ins().sshr_imm_s(lo, 63);
                let over = self.b.ins().icmp(IntCC::NotEqual, hi, s);
                if *op == IOp::And {
                    self.deopt_if(over);
                    return self.b.ins().band(lo, m);
                }
                if k.is_none_or(|k| k <= 0) {
                    let z = self.b.ins().icmp_imm_s(IntCC::Equal, m, 0);
                    self.fail_if(z, "zero_div", &[]);
                }
                let (x, y, done) = (self.block(), self.block(), self.block());
                let p = self.b.append_block_param(done, I64);
                self.brif(over, x, y);
                self.go(x);
                let v = self.raw_call("mul_mod", &[a, b, m]);
                self.jump(done, &[v]);
                self.go(y);
                let v = self.floor_div(lo, m, k.or(Some(-7)).filter(|k| *k != -7), true);
                self.jump(done, &[v]);
                self.go(done);
                p
            }
            E::BinF(op, a, b) => {
                let k = if let E::F(k) = **b { k != 0.0 } else { false };
                let (a, b) = (self.e(a), self.e(b));
                let (a, b) = (self.fit(a, F64), self.fit(b, F64));
                match op {
                    FOp::Add => self.b.ins().fadd(a, b),
                    FOp::Sub => self.b.ins().fsub(a, b),
                    FOp::Mul => self.b.ins().fmul(a, b),
                    FOp::Div => {
                        if !k {
                            let z = self.b.ins().f64const(0.0);
                            let c = self.b.ins().fcmp(FloatCC::Equal, b, z);
                            self.fail_if(c, "zero_div", &[]);
                        }
                        self.b.ins().fdiv(a, b)
                    }
                }
            }
            E::CmpI(..) | E::CmpF(..) => {
                let c = self.cmp(e);
                self.b.ins().uextend(I64, c)
            }
            E::Not(a) => {
                let v = self.ei(a);
                self.b.ins().bxor_imm_s(v, 1)
            }
            E::NegI(a) => {
                let v = self.ei(a);
                let z = self.c(0);
                let r = self.b.ins().ssub_overflow(z, v);
                self.overflow(r)
            }
            E::NegF(a) => {
                let v = self.ef(a);
                self.b.ins().fneg(v)
            }
            E::AbsF(a) => {
                let v = self.ef(a);
                self.b.ins().fabs(v)
            }
            E::Sqrt(a) => {
                let v = self.ef(a);
                self.b.ins().sqrt(v)
            }
            E::I2F(a) => {
                let v = self.ei(a);
                self.b.ins().fcvt_from_sint(F64, v)
            }
            E::I2N(a) => {
                let v = self.ei(a);
                if !matches!(**a, E::I(k) if k.unsigned_abs() <= 1 << 53) {
                    self.fits53(v);
                }
                self.b.ins().fcvt_from_sint(F64, v)
            }
            E::ChkN(a) => {
                let v = self.ef(a);
                let x = self.b.ins().fabs(v);
                let (lo, inf) = (self.b.ins().f64const(9007199254740992.0), self.b.ins().f64const(f64::INFINITY));
                let p = self.b.ins().fcmp(FloatCC::GreaterThanOrEqual, x, lo);
                let q = self.b.ins().fcmp(FloatCC::LessThan, x, inf);
                let c = self.b.ins().band(p, q);
                self.deopt_if(c);
                v
            }
            E::F2I(a) => {
                let v = self.ef(a);
                self.b.ins().fcvt_to_sint_sat(I64, v)
            }
            E::DivII(a, b) => {
                let k = if let E::I(k) = **b { Some(k) } else { None };
                let (a, b) = (self.ei(a), self.ei(b));
                if k.is_none_or(|k| k == 0) {
                    let z = self.b.ins().icmp_imm_s(IntCC::Equal, b, 0);
                    self.fail_if(z, "zero_div", &[]);
                }
                let wide = |me: &mut Self, v: Value| {
                    let x = me.b.ins().iadd_imm_s(v, 1 << 53);
                    me.b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, x, 1i64 << 54)
                };
                let mut c = wide(self, a);
                if k.is_none_or(|k| k.unsigned_abs() > 1 << 53) {
                    let d = wide(self, b);
                    c = self.b.ins().bor(c, d);
                }
                let (x, y, done) = (self.block(), self.block(), self.block());
                self.b.set_cold_block(x);
                let p = self.b.append_block_param(done, F64);
                self.brif(c, x, y);
                self.go(x);
                let v = self.raw_call("true_div", &[a, b]);
                self.jump(done, &[v]);
                self.go(y);
                let (f, g) = (self.b.ins().fcvt_from_sint(F64, a), self.b.ins().fcvt_from_sint(F64, b));
                let v = self.b.ins().fdiv(f, g);
                self.jump(done, &[v]);
                self.go(done);
                p
            }
            E::Cat(v) => {
                let v = self.es(v);
                let s = self.b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8 * v.len() as u32, 3));
                for (i, x) in v.iter().enumerate() {
                    self.b.ins().stack_store(I64, *x, s, 8 * i as i32);
                }
                let (p, n) = (self.b.ins().stack_addr(I64, s, 0), self.c(v.len() as i64));
                self.raw_call("cat", &[p, n])
            }
            E::TypeId(a) => {
                let p = self.e(a);
                let v = self.ld(self.hdr, I32, p, 0);
                self.b.ins().uextend(I64, v)
            }
            E::FnAddr(i) => {
                let r = self.m.declare_func_in_func(self.s.ids[*i as usize], self.b.func);
                self.b.ins().func_addr(I64, r)
            }
            E::Bits(a) => {
                let v = self.e(a);
                self.fit(v, I64)
            }
            E::FromBits(a, r) => {
                let v = self.e(a);
                self.fit(v, ty(*r))
            }
            E::If(c, a, b) => self.two(c, a, b),
            E::Block(s, a) => {
                self.stmts(s);
                self.e(a)
            }
            E::ListGet(l, i, r, nn) => {
                let (l, i) = (self.e(l), self.e(i));
                let i = self.index(l, i, *nn, "index_error");
                let p = self.slot(l, i);
                self.ld(self.data, ty(*r), p, 0)
            }
            E::ListGetU(l, i, r) => {
                let (l, i) = (self.e(l), self.e(i));
                let p = self.slot(l, i);
                self.ld(self.data, ty(*r), p, 0)
            }
            E::ListLen(l) => {
                let l = self.e(l);
                self.ld(self.hdr, I64, l, 16)
            }
            E::StrCode(s, i) => self.char(s, i, true),
            E::Closure(i, caps) => {
                if caps.is_empty() {
                    let p = *self.s.lone.entry(*i).or_insert_with(|| Box::leak(Box::new([T_FN as i64, 0])).as_mut_ptr());
                    return self.c(p as i64);
                }
                let v = self.es(caps);
                let p = self.alloc(1 + v.len(), T_FN);
                let r = self.m.declare_func_in_func(self.s.ids[*i as usize], self.b.func);
                let f = self.b.ins().func_addr(I64, r);
                self.st(self.hdr, f, p, 8);
                for (j, x) in v.into_iter().enumerate() {
                    self.st(self.hdr, x, p, 16 + 8 * j as i32);
                }
                p
            }
            E::Obj(t, a) => {
                let v = self.es(a);
                let p = self.alloc(v.len(), *t);
                for (j, x) in v.into_iter().enumerate() {
                    self.st(self.hdr, x, p, 8 + 8 * j as i32);
                }
                p
            }
        }
    }
    fn fits53(&mut self, v: Value) {
        let x = self.b.ins().iadd_imm_s(v, 1 << 53);
        let c = self.b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, x, 1i64 << 54);
        self.deopt_if(c);
    }
    /// `s[i]` as a code point or a one-character string; plain ASCII needs no call.
    fn char(&mut self, s: &E, i: &E, code: bool) -> Value {
        let nn = matches!(i, E::I(k) if *k >= 0);
        let (s, i0) = (self.e(s), self.e(i));
        let n = self.ld(self.hdr, I64, s, 24);
        let i = if nn { i0 } else { self.wrap(i0, n) };
        let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, n);
        self.fail_if(bad, "index_error", &[s]);
        let bytes = self.ld(self.hdr, I64, s, 8);
        let (x, y, done) = (self.block(), self.block(), self.block());
        self.b.set_cold_block(x);
        let p = self.b.append_block_param(done, I64);
        let c = self.b.ins().icmp(IntCC::NotEqual, bytes, n);
        self.brif(c, x, y);
        self.go(x);
        let v = self.raw_call(if code { "str_code" } else { "str_at" }, &[s, i]);
        self.jump(done, &[v]);
        self.go(y);
        let d = self.ld(self.hdr, I64, s, 32);
        let a = self.b.ins().iadd(d, i);
        let m = self.mem(self.data);
        let mut v = self.b.ins().uload8(I64, m, a, 0);
        if !code {
            let t = self.c(&raw const cx().chars as i64);
            let o = self.b.ins().ishl_imm_s(v, 3);
            let a = self.b.ins().iadd(t, o);
            v = self.ld(self.ctx, I64, a, 0);
        }
        self.jump(done, &[v]);
        self.go(done);
        p
    }
    fn rt(&mut self, n: &'static str, a: &[E]) -> Value {
        match n {
            "str_at" => return self.char(&a[0], &a[1], false),
            "not_none" => {
                let v = self.e(&a[0]);
                let c = self.b.ins().icmp_imm_s(IntCC::Equal, v, 0);
                self.deopt_if(c);
                return v;
            }
            "abs" => {
                let v = self.ei(&a[0]);
                let z = self.c(0);
                let r = self.b.ins().ssub_overflow(z, v);
                self.deopt_if(r.1);
                return self.b.ins().smax(v, r.0);
            }
            "sqrt" => {
                let v = self.e(&a[0]);
                let v = self.fit(v, F64);
                let z = self.b.ins().f64const(0.0);
                let c = self.b.ins().fcmp(FloatCC::LessThan, v, z);
                self.fail_if(c, "sqrt", &[v]);
                return self.b.ins().sqrt(v);
            }
            "list_pop" => {
                let l = self.e(&a[0]);
                let n = self.ld(self.hdr, I64, l, 16);
                let z = self.b.ins().icmp_imm_s(IntCC::Equal, n, 0);
                self.fail_if(z, "list_pop", &[l]);
                let n = self.b.ins().iadd_imm_s(n, -1);
                self.st(self.hdr, n, l, 16);
                let p = self.slot(l, n);
                return self.ld(self.data, I64, p, 0);
            }
            _ => {}
        }
        let v = self.es(a);
        self.call_rt(n, &v)
    }

    // ------------------------------------------------------------ statements

    fn stmts(&mut self, v: &[St]) {
        for s in v {
            if self.ended {
                return;
            }
            self.stmt(s);
        }
    }
    fn set(&mut self, l: u32, v: Value) {
        let v = self.fit(v, ty(self.f.locals[l as usize]));
        self.b.def_var(self.vars[l as usize], v);
    }
    fn ret(&mut self, v: Value) {
        self.tries(-(self.handlers.len() as i64));
        let v = self.fit(v, ty(self.f.ret));
        self.b.ins().return_(&[v]);
        self.end();
    }
    fn leave(&mut self, id: u32, exit: bool) {
        let l = self.loops.iter().rfind(|l| l.id == id).unwrap();
        let (d, b) = (l.depth, if exit { l.exit } else { l.next });
        self.tries(d as i64 - self.handlers.len() as i64);
        self.jump(b, &[]);
    }
    fn stmt(&mut self, s: &St) {
        match s {
            St::Do(e) => {
                self.e(e);
            }
            St::Let(l, e) => {
                let v = self.e(e);
                self.set(*l, v);
            }
            St::SetG(g, e) => {
                let v = self.e(e);
                let v = self.fit(v, I64);
                let a = self.c(unsafe { cx().globals.as_ptr().add(*g as usize) } as i64);
                self.st(self.ctx, v, a, 0);
            }
            St::Store(p, o, v) => {
                let (p, v) = (self.e(p), self.e(v));
                let g = if *o == 0 { self.data } else { self.hdr };
                self.st(g, v, p, *o);
            }
            St::ListSet(l, i, v, nn) => {
                let (l, i, v) = (self.e(l), self.e(i), self.e(v));
                let i = self.index(l, i, *nn, "set_index_error");
                let p = self.slot(l, i);
                self.st(self.data, v, p, 0);
            }
            St::Push(l, v) => {
                let (l, v) = (self.e(l), self.e(v));
                let n = self.ld(self.hdr, I64, l, 16);
                let c = self.ld(self.hdr, I64, l, 24);
                let (slow, k) = (self.block(), self.block());
                self.b.set_cold_block(slow);
                let full = self.b.ins().icmp(IntCC::Equal, n, c);
                self.brif(full, slow, k);
                self.go(slow);
                self.raw_call("list_grow", &[l]);
                self.jump(k, &[]);
                self.go(k);
                let p = self.slot(l, n);
                self.st(self.data, v, p, 0);
                let n = self.b.ins().iadd_imm_s(n, 1);
                self.st(self.hdr, n, l, 16);
            }
            St::If(c, a, b) => {
                let (x, done) = (self.block(), self.block());
                let y = if b.is_empty() { done } else { self.block() };
                self.br(c, x, y);
                self.go(x);
                self.stmts(a);
                let mut open = !self.ended;
                self.jump(done, &[]);
                if !b.is_empty() {
                    self.go(y);
                    self.stmts(b);
                    open |= !self.ended;
                    self.jump(done, &[]);
                } else {
                    open = true;
                }
                self.go(done);
                self.ended = !open;
            }
            St::Loop(id, c, body, step) => {
                let (top, next, exit) = (self.block(), self.block(), self.block());
                let enter = |me: &mut Self| match c {
                    Some(c) => me.br(c, top, exit),
                    None => {
                        me.b.ins().jump(top, &[]);
                    }
                };
                enter(self);
                self.loops.push(LoopC { id: *id, next, exit, depth: self.handlers.len() });
                self.go(top);
                self.poll();
                self.stmts(body);
                self.jump(next, &[]);
                self.loops.pop();
                self.go(next);
                self.stmts(step);
                enter(self);
                self.go(exit);
            }
            St::Break(id) => self.leave(*id, true),
            St::Continue(id) => self.leave(*id, false),
            St::Ret(e) => {
                let v = match e {
                    Some(e) => self.e(e),
                    None => self.c(0),
                };
                self.ret(v);
            }
            St::Try(body, l, h) => {
                let (hb, done) = (self.block(), self.block());
                self.tries(1);
                self.handlers.push(hb);
                self.stmts(body);
                self.handlers.pop();
                let mut open = !self.ended;
                if open {
                    self.tries(-1);
                }
                self.jump(done, &[]);
                self.go(hb);
                self.tries(-1);
                let a = self.c(&raw const cx().exc as i64);
                let x = self.ld(self.ctx, I64, a, 0);
                let z = self.c(0);
                self.st(self.ctx, z, a, 0);
                self.set(*l, x);
                self.stmts(h);
                open |= !self.ended;
                self.jump(done, &[]);
                self.go(done);
                self.ended = !open;
            }
            St::Outside(n, b) => {
                let n = *n as usize;
                self.tries(-(n as i64));
                let keep = self.handlers.split_off(self.handlers.len() - n);
                self.stmts(b);
                self.handlers.extend(keep);
                if !self.ended {
                    self.tries(n as i64);
                }
            }
            St::Deopt => {
                let d = self.deopt();
                self.jump(d, &[]);
            }
        }
    }

    fn poll(&mut self) {
        if !self.s.poll || self.ended {
            return;
        }
        let halt = match self.halt {
            Some(b) => b,
            None => {
                let b = self.b.create_block();
                self.b.set_cold_block(b);
                self.halt = Some(b);
                b
            }
        };
        let a = self.b.ins().iconst(I64, &crate::mem::STOP as *const _ as i64);
        let v = self.b.ins().atomic_load(cranelift_codegen::ir::types::I8, MemFlagsData::trusted(), a);
        let go = self.b.create_block();
        self.b.ins().brif(v, halt, &[], go, &[]);
        self.b.switch_to_block(go);
    }
    fn function(mut self) {
        let entry = self.block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        self.vars = self.f.locals.iter().map(|r| self.b.declare_var(ty(*r))).collect();
        let ps: Vec<Value> = self.b.block_params(entry).to_vec();
        let mut order: Vec<u32> = self.f.env.into_iter().collect();
        order.extend(&self.f.params);
        let given: HashSet<u32> = order.iter().copied().collect();
        let (zi, zf) = (self.c(0), self.b.ins().f64const(0.0));
        for (i, r) in self.f.locals.iter().enumerate() {
            if !given.contains(&(i as u32)) {
                self.b.def_var(self.vars[i], if *r == Rep::F { zf } else { zi });
            }
        }
        for (l, v) in order.into_iter().zip(ps) {
            self.b.def_var(self.vars[l as usize], v);
        }
        self.poll();
        self.stmts(&self.f.body);
        let z = self.c(0);
        self.ret(z);
        // The block after a return is never reached.
        self.b.ins().trap(TrapCode::unwrap_user(1));
        if let Some(d) = self.deopt {
            self.b.switch_to_block(d);
            self.raw_call("deopt", &[]);
            self.b.ins().trap(TrapCode::unwrap_user(1));
        }
        if let Some(d) = self.halt {
            self.b.switch_to_block(d);
            self.raw_call("halt", &[]);
            self.b.ins().trap(TrapCode::unwrap_user(1));
        }
        if let Some(d) = self.bail {
            self.b.switch_to_block(d);
            let z = self.c(0);
            let v = self.fit(z, ty(self.f.ret));
            self.b.ins().return_(&[v]);
        }
        self.b.seal_all_blocks();
        let cfg = self.m.target_config();
        self.b.finalize(cfg);
    }
}

/// Functions that can run while a `try` further up is waiting. Only those have to look
/// for exceptions after every call.
fn covered(p: &mut Program) -> Vec<bool> {
    let quiet: HashSet<&str> = rt::QUIET.iter().copied().collect();
    let n = p.fns.len();
    // What the runtime or a function value may call.
    let mut hooks: Vec<u32> = (0..n as u32).filter(|i| p.fns[*i as usize].env.is_some()).collect();
    for c in &p.classes {
        hooks.extend([c.eq, c.hash, c.lt, c.str, c.repr].into_iter().flatten());
    }
    let calls = |b: &mut [St]| {
        let (mut v, mut any) = (vec![], false);
        each_e(b, &mut |e| match e {
            E::Call(i, _) => v.push(*i),
            E::CallPtr(..) => any = true,
            E::Rt(n, _) => any |= !quiet.contains(n),
            _ => {}
        });
        if any {
            v.extend(&hooks);
        }
        v
    };
    let mut work = vec![];
    let mut edges = vec![];
    for f in &mut p.fns {
        edges.push(calls(&mut f.body));
        each_try(&mut f.body, &mut |b| work.extend(calls(b)));
    }
    let mut out = vec![false; n];
    while let Some(i) = work.pop() {
        if !std::mem::replace(&mut out[i as usize], true) {
            work.extend(&edges[i as usize]);
        }
    }
    out
}
fn each_try(b: &mut [St], f: &mut dyn FnMut(&mut [St])) {
    for s in b.iter_mut() {
        match s {
            St::Try(a, _, h) => {
                f(a);
                each_try(a, f);
                each_try(h, f);
            }
            St::If(_, a, b) | St::Loop(_, _, a, b) => {
                each_try(a, f);
                each_try(b, f);
            }
            St::Outside(_, a) => each_try(a, f),
            _ => {}
        }
    }
}

extern "C" fn entry() {
    let here = 0usize;
    cx().stack = &here as *const usize as usize;
    let f: extern "C" fn() -> i64 = unsafe { std::mem::transmute(MAIN) };
    f();
    std::hint::black_box(&here);
}
/// Stack a compiled program may use.
pub const STACK: usize = 200 << 20;
static mut MAIN: *const u8 = std::ptr::null();

pub fn compile(p: &mut Program, limit: usize, poll: bool) -> JITModule {
    gc::init(limit);
    rt::reset();
    let mut fl = cranelift_codegen::settings::builder();
    for (k, v) in [
        ("opt_level", "speed"),
        ("use_colocated_libcalls", "false"),
        ("is_pic", "false"),
        ("enable_verifier", if cfg!(debug_assertions) { "true" } else { "false" }),
        ("unwind_info", "false"),
        ("enable_probestack", "false"),
    ] {
        fl.set(k, v).unwrap();
    }
    let isa = cranelift_native::builder().unwrap().finish(cranelift_codegen::settings::Flags::new(fl)).unwrap();
    let cc = isa.default_call_conv();
    let mut m = JITModule::new(JITBuilder::with_isa(isa, cranelift_module::default_libcall_names()));
    let cov = covered(p);
    let c = cx();
    c.set_types(std::mem::take(&mut p.types), std::mem::take(&mut p.classes));
    c.globals = vec![0; p.globals.max(1)];
    let mut s = Shared {
        prog: p,
        rts: rt::table().into_iter().map(|r| (r.name, r)).collect(),
        quiet: rt::QUIET.iter().copied().collect(),
        ids: vec![],
        strs: HashMap::new(),
        lone: HashMap::new(),
        covered: cov,
        cc,
        poll,
    };
    for (i, f) in s.prog.fns.iter().enumerate() {
        let mut sig = Signature::new(cc);
        if f.env.is_some() {
            sig.params.push(AbiParam::new(I64));
        }
        sig.params.extend(f.params.iter().map(|l| AbiParam::new(ty(f.locals[*l as usize]))));
        sig.returns.push(AbiParam::new(ty(f.ret)));
        s.ids.push(m.declare_function(&format!("f{i}"), Linkage::Local, &sig).unwrap());
    }
    let mut fc = FunctionBuilderContext::new();
    let mut ctx = m.make_context();
    for i in 0..s.prog.fns.len() {
        let f = &s.prog.fns[i];
        ctx.func.signature = m.declarations().get_function_decl(s.ids[i]).signature.clone();
        let b = FunctionBuilder::new(&mut ctx.func, &mut fc);
        let b = b;
        let mut region = |n: u32| b.func.dfg.alias_regions.insert(AliasRegionData { user_id: n, description: "".into() });
        let (hdr, data, cr) = (region(0), region(1), region(2));
        let covered = s.covered[i];
        Cg {
            b,
            m: &mut m,
            s: &mut s,
            f,
            vars: vec![],
            handlers: vec![],
            loops: vec![],
            deopt: None,
            halt: None,
            bail: None,
            covered,
            hdr,
            data,
            ctx: cr,
            ended: false,
        }
        .function();
        if std::env::var_os("TENGWAR_IR").is_some() {
            eprintln!("; {}\n{}", f.name, ctx.func.display());
        }
        if let Err(e) = m.define_function(s.ids[i], &mut ctx) {
            panic!("{}: {e:?}\n{}", f.name, ctx.func.display());
        }
        m.clear_context(&mut ctx);
    }
    m.finalize_definitions().unwrap();
    c.fns = s.ids.iter().map(|i| m.get_finalized_function(*i)).collect();
    for (i, p) in &s.lone {
        unsafe { *p.add(1) = c.fns[*i as usize] as i64 };
    }
    unsafe { MAIN = c.fns[s.prog.main as usize] };
    m
}

/// Run what `compile` made. The caller must rewind the host before running it again elsewhere.
pub fn run() -> Outcome {
    let c = cx();
    c.tries = 0;
    c.lazy = 0;
    c.exc = std::ptr::null_mut();
    // Runaway recursion should hit a wall long before the whole stack is used up.
    let here = 0usize;
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let wall = ((&here as *const usize as usize - STACK) / page * page) as *mut libc::c_void;
    let r = unsafe {
        libc::mprotect(wall, page, libc::PROT_NONE);
        let r = gc::tw_enter(entry);
        libc::mprotect(wall, page, libc::PROT_READ | libc::PROT_WRITE);
        r
    };
    match r {
        0 => Outcome::Done,
        gc::EX_DONE => Outcome::Exit(crate::host::with(|h| h.exit.take()).unwrap_or(0)),
        gc::EX_OOM => Outcome::OutOfMemory,
        gc::EX_HALT => Outcome::Halted,
        _ => Outcome::Again,
    }
}
