"""
TENGWAR Interpreter

Tree-walking evaluator for the TENGWAR AST.
Supports closures, recursion, pattern matching, mutable state,
and parallel execution.
"""
import hashlib
import concurrent.futures
import json
from typing import Any, Dict, List, Optional
from .ast_nodes import *
from .errors import RuntimeError_, ProofError


class TengwarValue:
    """Base class for all TENGWAR runtime values"""
    pass


class TengwarInt(TengwarValue):
    def __init__(self, value: int):
        self.value = value
    def __repr__(self): return str(self.value)
    def __eq__(self, other): return isinstance(other, TengwarInt) and self.value == other.value
    def __hash__(self): return hash(self.value)


class TengwarFloat(TengwarValue):
    def __init__(self, value: float):
        self.value = value
    def __repr__(self): return str(self.value)
    def __eq__(self, other): return isinstance(other, TengwarFloat) and self.value == other.value
    def __hash__(self): return hash(self.value)


class TengwarStr(TengwarValue):
    def __init__(self, value: str):
        self.value = value
    def __repr__(self): return f'"{self.value}"'
    def __eq__(self, other): return isinstance(other, TengwarStr) and self.value == other.value
    def __hash__(self): return hash(self.value)


class TengwarBool(TengwarValue):
    def __init__(self, value: bool):
        self.value = value
    def __repr__(self): return 'true' if self.value else 'false'
    def __eq__(self, other): return isinstance(other, TengwarBool) and self.value == other.value
    def __hash__(self): return hash(self.value)


class TengwarUnit(TengwarValue):
    def __repr__(self): return '∅'
    def __eq__(self, other): return isinstance(other, TengwarUnit)
    def __hash__(self): return hash(None)


class TengwarTuple(TengwarValue):
    def __init__(self, elements: list):
        self.elements = elements
    def __repr__(self): return '⟨' + ' '.join(repr(e) for e in self.elements) + '⟩'
    def __eq__(self, other): return isinstance(other, TengwarTuple) and self.elements == other.elements


class TengwarVector(TengwarValue):
    def __init__(self, elements: list):
        self.elements = list(elements)
    def __repr__(self): return '⟦' + ' '.join(repr(e) for e in self.elements) + '⟧'
    def __eq__(self, other): return isinstance(other, TengwarVector) and self.elements == other.elements


class TengwarClosure(TengwarValue):
    def __init__(self, params: list, body, env: 'Environment', name: str = ""):
        self.params = params
        self.body = body
        self.env = env
        self.name = name
    def __repr__(self):
        params = ' '.join(p for p in self.params)
        return f'(λ {params} ...)'


class TengwarBuiltin(TengwarValue):
    def __init__(self, name: str, func):
        self.name = name
        self.func = func
    def __repr__(self): return f'<builtin:{self.name}>'


class TengwarMutableCell(TengwarValue):
    def __init__(self, value: TengwarValue):
        self.value = value
    def __repr__(self): return f'(μ {repr(self.value)})'


class TengwarModule(TengwarValue):
    def __init__(self, name: str, bindings: Dict[str, TengwarValue], addr: str = ""):
        self.name = name
        self.bindings = bindings
        self.addr = addr
    def __repr__(self): return f'(□ {self.name or self.addr})'


class Environment:
    """Lexically scoped environment with content-addressable store"""

    def __init__(self, parent: Optional['Environment'] = None):
        self.bindings: Dict[str, TengwarValue] = {}
        self.parent = parent
        self.content_store: Dict[str, TengwarValue] = {}  # @addr → value

    def get(self, name: str) -> TengwarValue:
        if name in self.bindings:
            return self.bindings[name]
        if self.parent:
            return self.parent.get(name)
        raise RuntimeError_(f"Unbound identifier: {name}")

    def set(self, name: str, value: TengwarValue):
        self.bindings[name] = value

    def store(self, addr: str, value: TengwarValue):
        """Store a value at a content address"""
        self.content_store[addr] = value
        # Also propagate to root
        env = self
        while env.parent:
            env = env.parent
        if env is not self:
            env.content_store[addr] = value

    def lookup_addr(self, addr: str) -> TengwarValue:
        """Look up a content-addressed value"""
        if addr in self.content_store:
            return self.content_store[addr]
        if self.parent:
            return self.parent.lookup_addr(addr)
        raise RuntimeError_(f"Unknown address: {addr}")

    def child(self) -> 'Environment':
        return Environment(parent=self)


def content_hash(value: str) -> str:
    """Generate a short content hash"""
    return hashlib.sha256(value.encode()).hexdigest()[:8]


class Interpreter:
    def __init__(self):
        self.global_env = Environment()
        self._setup_stdlib()
        self.trace = False  # Set to True for debug output

    def _setup_stdlib(self):
        """Install standard library functions"""
        env = self.global_env

        # I/O
        env.set('print', TengwarBuiltin('print', self._builtin_print))
        env.set('println', TengwarBuiltin('println', self._builtin_println))
        env.set('str', TengwarBuiltin('str', self._builtin_str))
        env.set('repr', TengwarBuiltin('repr', self._builtin_repr))
        env.set('input', TengwarBuiltin('input', self._builtin_input))

        # Type checks
        env.set('int?', TengwarBuiltin('int?', lambda args: TengwarBool(isinstance(args[0], TengwarInt))))
        env.set('float?', TengwarBuiltin('float?', lambda args: TengwarBool(isinstance(args[0], TengwarFloat))))
        env.set('str?', TengwarBuiltin('str?', lambda args: TengwarBool(isinstance(args[0], TengwarStr))))
        env.set('bool?', TengwarBuiltin('bool?', lambda args: TengwarBool(isinstance(args[0], TengwarBool))))
        env.set('unit?', TengwarBuiltin('unit?', lambda args: TengwarBool(isinstance(args[0], TengwarUnit))))
        env.set('vec?', TengwarBuiltin('vec?', lambda args: TengwarBool(isinstance(args[0], TengwarVector))))
        env.set('tuple?', TengwarBuiltin('tuple?', lambda args: TengwarBool(isinstance(args[0], TengwarTuple))))
        env.set('fn?', TengwarBuiltin('fn?', lambda args: TengwarBool(isinstance(args[0], (TengwarClosure, TengwarBuiltin)))))

        # Type conversions
        env.set('to-int', TengwarBuiltin('to-int', self._builtin_to_int))
        env.set('to-float', TengwarBuiltin('to-float', self._builtin_to_float))
        env.set('to-str', TengwarBuiltin('to-str', self._builtin_to_str))

        # Math
        env.set('abs', TengwarBuiltin('abs', lambda args: self._num_op(args[0], abs)))
        env.set('min', TengwarBuiltin('min', lambda args: self._num_cmp(args, min)))
        env.set('max', TengwarBuiltin('max', lambda args: self._num_cmp(args, max)))
        env.set('pow', TengwarBuiltin('pow', self._builtin_pow))
        env.set('sqrt', TengwarBuiltin('sqrt', self._builtin_sqrt))
        env.set('mod', TengwarBuiltin('mod', self._builtin_mod))

        # String ops
        env.set('len', TengwarBuiltin('len', self._builtin_len))
        env.set('concat', TengwarBuiltin('concat', self._builtin_concat))
        env.set('substr', TengwarBuiltin('substr', self._builtin_substr))
        env.set('split', TengwarBuiltin('split', self._builtin_split))
        env.set('join', TengwarBuiltin('join', self._builtin_join))
        env.set('upper', TengwarBuiltin('upper', self._builtin_upper))
        env.set('lower', TengwarBuiltin('lower', self._builtin_lower))
        env.set('trim', TengwarBuiltin('trim', self._builtin_trim))
        env.set('contains', TengwarBuiltin('contains', self._builtin_contains))
        env.set('replace', TengwarBuiltin('replace', self._builtin_replace))

        # Vector/sequence ops
        env.set('vec', TengwarBuiltin('vec', lambda args: TengwarVector(list(args))))
        env.set('push', TengwarBuiltin('push', self._builtin_push))
        env.set('pop', TengwarBuiltin('pop', self._builtin_pop))
        env.set('get', TengwarBuiltin('get', self._builtin_get))
        env.set('set-at', TengwarBuiltin('set-at', self._builtin_set_at))
        env.set('slice', TengwarBuiltin('slice', self._builtin_slice))
        env.set('map', TengwarBuiltin('map', self._builtin_map))
        env.set('filter', TengwarBuiltin('filter', self._builtin_filter))
        env.set('reduce', TengwarBuiltin('reduce', self._builtin_reduce))
        env.set('range', TengwarBuiltin('range', self._builtin_range))
        env.set('reverse', TengwarBuiltin('reverse', self._builtin_reverse))
        env.set('sort', TengwarBuiltin('sort', self._builtin_sort))
        env.set('flatten', TengwarBuiltin('flatten', self._builtin_flatten))
        env.set('zip', TengwarBuiltin('zip', self._builtin_zip))
        env.set('enumerate', TengwarBuiltin('enumerate', self._builtin_enumerate))
        env.set('head', TengwarBuiltin('head', self._builtin_head))
        env.set('tail', TengwarBuiltin('tail', self._builtin_tail))
        env.set('empty?', TengwarBuiltin('empty?', self._builtin_empty))

        # Tuple ops
        env.set('tuple', TengwarBuiltin('tuple', lambda args: TengwarTuple(list(args))))
        env.set('fst', TengwarBuiltin('fst', lambda args: self._expect_tuple(args[0]).elements[0]))
        env.set('snd', TengwarBuiltin('snd', lambda args: self._expect_tuple(args[0]).elements[1]))
        env.set('nth', TengwarBuiltin('nth', self._builtin_nth))

        # Mutable cell ops
        env.set('deref', TengwarBuiltin('deref', self._builtin_deref))
        env.set('set!', TengwarBuiltin('set!', self._builtin_set_mut))

        # Hash / content addressing
        env.set('hash', TengwarBuiltin('hash', self._builtin_hash))

        # Functional
        env.set('compose', TengwarBuiltin('compose', self._builtin_compose))
        env.set('apply', TengwarBuiltin('apply', self._builtin_apply))
        env.set('identity', TengwarBuiltin('identity', lambda args: args[0]))
        env.set('sum', TengwarBuiltin('sum', self._builtin_sum))
        env.set('product', TengwarBuiltin('product', self._builtin_product))
        env.set('count', TengwarBuiltin('count', self._builtin_count))
        env.set('any', TengwarBuiltin('any', self._builtin_any))
        env.set('all', TengwarBuiltin('all', self._builtin_all))

        # Error handling
        env.set('err', TengwarBuiltin('err', self._builtin_err))
        env.set('try', TengwarBuiltin('try', self._builtin_try))

        # Operators as first-class functions
        env.set('+', TengwarBuiltin('+', lambda args: self._eval_binop('+', args[0], args[1])))
        env.set('-', TengwarBuiltin('-', lambda args: self._eval_binop('-', args[0], args[1]) if len(args) == 2 else self._eval_unop('-', args[0])))
        env.set('*', TengwarBuiltin('*', lambda args: self._eval_binop('*', args[0], args[1])))
        env.set('/', TengwarBuiltin('/', lambda args: self._eval_binop('/', args[0], args[1])))
        env.set('%', TengwarBuiltin('%', lambda args: self._eval_binop('%', args[0], args[1])))
        env.set('=', TengwarBuiltin('=', lambda args: self._eval_binop('=', args[0], args[1])))
        env.set('!=', TengwarBuiltin('!=', lambda args: self._eval_binop('!=', args[0], args[1])))
        env.set('<', TengwarBuiltin('<', lambda args: self._eval_binop('<', args[0], args[1])))
        env.set('>', TengwarBuiltin('>', lambda args: self._eval_binop('>', args[0], args[1])))
        env.set('<=', TengwarBuiltin('<=', lambda args: self._eval_binop('<=', args[0], args[1])))
        env.set('>=', TengwarBuiltin('>=', lambda args: self._eval_binop('>=', args[0], args[1])))
        env.set('&', TengwarBuiltin('&', lambda args: self._eval_binop('&', args[0], args[1])))
        env.set('|', TengwarBuiltin('|', lambda args: self._eval_binop('|', args[0], args[1])))
        env.set('!', TengwarBuiltin('!', lambda args: self._eval_unop('!', args[0])))

    # === BUILTIN IMPLEMENTATIONS ===

    def _builtin_print(self, args):
        parts = [self._display(a) for a in args]
        print(' '.join(parts), end='')
        return TengwarUnit()

    def _builtin_println(self, args):
        parts = [self._display(a) for a in args]
        print(' '.join(parts))
        return TengwarUnit()

    def _builtin_str(self, args):
        return TengwarStr(self._display(args[0]))

    def _builtin_repr(self, args):
        return TengwarStr(repr(args[0]))

    def _builtin_input(self, args):
        prompt = self._display(args[0]) if args else ""
        return TengwarStr(input(prompt))

    def _builtin_to_int(self, args):
        v = args[0]
        if isinstance(v, TengwarInt): return v
        if isinstance(v, TengwarFloat): return TengwarInt(int(v.value))
        if isinstance(v, TengwarStr): return TengwarInt(int(v.value))
        if isinstance(v, TengwarBool): return TengwarInt(1 if v.value else 0)
        raise RuntimeError_(f"Cannot convert {type(v).__name__} to int")

    def _builtin_to_float(self, args):
        v = args[0]
        if isinstance(v, TengwarFloat): return v
        if isinstance(v, TengwarInt): return TengwarFloat(float(v.value))
        if isinstance(v, TengwarStr): return TengwarFloat(float(v.value))
        raise RuntimeError_(f"Cannot convert {type(v).__name__} to float")

    def _builtin_to_str(self, args):
        return TengwarStr(self._display(args[0]))

    def _num_op(self, val, op):
        if isinstance(val, TengwarInt): return TengwarInt(op(val.value))
        if isinstance(val, TengwarFloat): return TengwarFloat(op(val.value))
        raise RuntimeError_(f"Expected number, got {type(val).__name__}")

    def _num_cmp(self, args, op):
        nums = [a.value for a in args]
        result = op(nums)
        if isinstance(args[0], TengwarFloat) or isinstance(args[1] if len(args) > 1 else args[0], TengwarFloat):
            return TengwarFloat(result)
        return TengwarInt(result)

    def _builtin_pow(self, args):
        base, exp = args[0].value, args[1].value
        if isinstance(args[0], TengwarFloat) or isinstance(args[1], TengwarFloat):
            return TengwarFloat(base ** exp)
        return TengwarInt(base ** exp)

    def _builtin_sqrt(self, args):
        import math
        return TengwarFloat(math.sqrt(args[0].value))

    def _builtin_mod(self, args):
        return TengwarInt(args[0].value % args[1].value)

    def _builtin_len(self, args):
        v = args[0]
        if isinstance(v, TengwarStr): return TengwarInt(len(v.value))
        if isinstance(v, TengwarVector): return TengwarInt(len(v.elements))
        if isinstance(v, TengwarTuple): return TengwarInt(len(v.elements))
        raise RuntimeError_(f"Cannot get length of {type(v).__name__}")

    def _builtin_concat(self, args):
        if isinstance(args[0], TengwarStr):
            return TengwarStr(''.join(a.value for a in args))
        if isinstance(args[0], TengwarVector):
            result = []
            for a in args:
                result.extend(a.elements)
            return TengwarVector(result)
        raise RuntimeError_(f"Cannot concat {type(args[0]).__name__}")

    def _builtin_substr(self, args):
        s, start = args[0].value, args[1].value
        end = args[2].value if len(args) > 2 else len(s)
        return TengwarStr(s[start:end])

    def _builtin_split(self, args):
        s, sep = args[0].value, args[1].value
        return TengwarVector([TengwarStr(p) for p in s.split(sep)])

    def _builtin_join(self, args):
        sep = args[0].value
        vec = args[1]
        return TengwarStr(sep.join(self._display(e) for e in vec.elements))

    def _builtin_upper(self, args):
        return TengwarStr(args[0].value.upper())

    def _builtin_lower(self, args):
        return TengwarStr(args[0].value.lower())

    def _builtin_trim(self, args):
        return TengwarStr(args[0].value.strip())

    def _builtin_contains(self, args):
        if isinstance(args[0], TengwarStr):
            return TengwarBool(args[1].value in args[0].value)
        if isinstance(args[0], TengwarVector):
            return TengwarBool(args[1] in args[0].elements)
        raise RuntimeError_(f"Cannot check containment in {type(args[0]).__name__}")

    def _builtin_replace(self, args):
        return TengwarStr(args[0].value.replace(args[1].value, args[2].value))

    def _builtin_push(self, args):
        vec = args[0]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("push requires a vector")
        return TengwarVector(vec.elements + [args[1]])

    def _builtin_pop(self, args):
        vec = args[0]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("pop requires a vector")
        if not vec.elements:
            raise RuntimeError_("Cannot pop from empty vector")
        return TengwarTuple([TengwarVector(vec.elements[:-1]), vec.elements[-1]])

    def _builtin_get(self, args):
        col, idx = args[0], args[1].value
        if isinstance(col, TengwarVector):
            if idx < 0 or idx >= len(col.elements):
                raise RuntimeError_(f"Index {idx} out of bounds (len={len(col.elements)})")
            return col.elements[idx]
        if isinstance(col, TengwarTuple):
            return col.elements[idx]
        if isinstance(col, TengwarStr):
            return TengwarStr(col.value[idx])
        raise RuntimeError_(f"Cannot index into {type(col).__name__}")

    def _builtin_set_at(self, args):
        vec, idx, val = args[0], args[1].value, args[2]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("set-at requires a vector")
        new_elements = list(vec.elements)
        new_elements[idx] = val
        return TengwarVector(new_elements)

    def _builtin_slice(self, args):
        vec, start = args[0], args[1].value
        end = args[2].value if len(args) > 2 else len(vec.elements)
        return TengwarVector(vec.elements[start:end])

    def _builtin_map(self, args):
        fn, vec = args[0], args[1]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("map requires a vector")
        return TengwarVector([self._call_function(fn, [e]) for e in vec.elements])

    def _builtin_filter(self, args):
        fn, vec = args[0], args[1]
        result = []
        for e in vec.elements:
            if self._is_truthy(self._call_function(fn, [e])):
                result.append(e)
        return TengwarVector(result)

    def _builtin_reduce(self, args):
        fn, init, vec = args[0], args[1], args[2]
        acc = init
        for e in vec.elements:
            acc = self._call_function(fn, [acc, e])
        return acc

    def _builtin_range(self, args):
        start = 0
        step = 1
        if len(args) == 1:
            end = args[0].value
        elif len(args) == 2:
            start, end = args[0].value, args[1].value
        else:
            start, end, step = args[0].value, args[1].value, args[2].value
        return TengwarVector([TengwarInt(i) for i in range(start, end, step)])

    def _builtin_reverse(self, args):
        v = args[0]
        if isinstance(v, TengwarVector): return TengwarVector(list(reversed(v.elements)))
        if isinstance(v, TengwarStr): return TengwarStr(v.value[::-1])
        raise RuntimeError_(f"Cannot reverse {type(v).__name__}")

    def _builtin_sort(self, args):
        vec = args[0]
        key_fn = args[1] if len(args) > 1 else None
        if key_fn:
            return TengwarVector(sorted(vec.elements, key=lambda e: self._call_function(key_fn, [e]).value))
        return TengwarVector(sorted(vec.elements, key=lambda e: e.value))

    def _builtin_flatten(self, args):
        result = []
        for e in args[0].elements:
            if isinstance(e, TengwarVector):
                result.extend(e.elements)
            else:
                result.append(e)
        return TengwarVector(result)

    def _builtin_zip(self, args):
        vecs = [a.elements for a in args]
        return TengwarVector([
            TengwarTuple(list(elems)) for elems in zip(*vecs)
        ])

    def _builtin_enumerate(self, args):
        vec = args[0]
        return TengwarVector([
            TengwarTuple([TengwarInt(i), e]) for i, e in enumerate(vec.elements)
        ])

    def _builtin_head(self, args):
        vec = args[0]
        if not vec.elements:
            raise RuntimeError_("head of empty vector")
        return vec.elements[0]

    def _builtin_tail(self, args):
        vec = args[0]
        if not vec.elements:
            raise RuntimeError_("tail of empty vector")
        return TengwarVector(vec.elements[1:])

    def _builtin_empty(self, args):
        v = args[0]
        if isinstance(v, TengwarVector): return TengwarBool(len(v.elements) == 0)
        if isinstance(v, TengwarStr): return TengwarBool(len(v.value) == 0)
        return TengwarBool(False)

    def _builtin_nth(self, args):
        col, idx = args[0], args[1].value
        if isinstance(col, TengwarTuple): return col.elements[idx]
        if isinstance(col, TengwarVector): return col.elements[idx]
        raise RuntimeError_(f"Cannot nth into {type(col).__name__}")

    def _builtin_deref(self, args):
        cell = args[0]
        if not isinstance(cell, TengwarMutableCell):
            raise RuntimeError_("deref requires a mutable cell")
        return cell.value

    def _builtin_set_mut(self, args):
        cell, value = args[0], args[1]
        if not isinstance(cell, TengwarMutableCell):
            raise RuntimeError_("set! requires a mutable cell")
        cell.value = value
        return value

    def _builtin_hash(self, args):
        return TengwarStr(content_hash(self._display(args[0])))

    def _builtin_compose(self, args):
        f, g = args[0], args[1]
        def composed(call_args):
            return self._call_function(f, [self._call_function(g, call_args)])
        return TengwarBuiltin('composed', composed)

    def _builtin_sum(self, args):
        vec = args[0]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("sum requires a vector")
        total = 0
        use_float = False
        for e in vec.elements:
            if isinstance(e, TengwarFloat):
                use_float = True
            total += e.value
        return TengwarFloat(total) if use_float else TengwarInt(total)

    def _builtin_product(self, args):
        vec = args[0]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("product requires a vector")
        total = 1
        use_float = False
        for e in vec.elements:
            if isinstance(e, TengwarFloat):
                use_float = True
            total *= e.value
        return TengwarFloat(total) if use_float else TengwarInt(total)

    def _builtin_count(self, args):
        fn, vec = args[0], args[1]
        if not isinstance(vec, TengwarVector):
            raise RuntimeError_("count requires a vector")
        return TengwarInt(sum(1 for e in vec.elements if self._is_truthy(self._call_function(fn, [e]))))

    def _builtin_any(self, args):
        fn, vec = args[0], args[1]
        return TengwarBool(any(self._is_truthy(self._call_function(fn, [e])) for e in vec.elements))

    def _builtin_all(self, args):
        fn, vec = args[0], args[1]
        return TengwarBool(all(self._is_truthy(self._call_function(fn, [e])) for e in vec.elements))

    def _builtin_apply(self, args):
        fn, arg_vec = args[0], args[1]
        if isinstance(arg_vec, TengwarVector):
            return self._call_function(fn, arg_vec.elements)
        if isinstance(arg_vec, TengwarTuple):
            return self._call_function(fn, arg_vec.elements)
        return self._call_function(fn, [arg_vec])

    def _builtin_err(self, args):
        raise RuntimeError_(self._display(args[0]) if args else "error")

    def _builtin_try(self, args):
        fn, handler = args[0], args[1]
        try:
            result = self._call_function(fn, [])
            return TengwarTuple([TengwarBool(True), result])
        except (RuntimeError_, ProofError) as e:
            return TengwarTuple([TengwarBool(False), TengwarStr(str(e))])

    # === HELPERS ===

    def _expect_tuple(self, v):
        if not isinstance(v, TengwarTuple):
            raise RuntimeError_(f"Expected tuple, got {type(v).__name__}")
        return v

    def _display(self, v: TengwarValue) -> str:
        if isinstance(v, TengwarStr): return v.value
        return repr(v)

    def _is_truthy(self, v: TengwarValue) -> bool:
        if isinstance(v, TengwarBool): return v.value
        if isinstance(v, TengwarUnit): return False
        if isinstance(v, TengwarInt): return v.value != 0
        if isinstance(v, TengwarStr): return len(v.value) > 0
        if isinstance(v, TengwarVector): return len(v.elements) > 0
        return True

    def _call_function(self, fn: TengwarValue, args: list) -> TengwarValue:
        if isinstance(fn, TengwarBuiltin):
            return fn.func(args)
        if isinstance(fn, TengwarClosure):
            child_env = fn.env.child()
            for param, arg in zip(fn.params, args):
                child_env.set(param, arg)
            # Support partial application
            if len(args) < len(fn.params):
                remaining = fn.params[len(args):]
                return TengwarClosure(remaining, fn.body, child_env, fn.name)
            return self.eval(fn.body, child_env)
        raise RuntimeError_(f"Cannot call {type(fn).__name__}")

    def _get_identifier_name(self, node: ASTNode) -> str:
        if isinstance(node, Symbol): return node.name
        if isinstance(node, HashId): return node.hash
        if isinstance(node, AddrRef): return node.addr
        raise RuntimeError_(f"Expected identifier, got {type(node).__name__}")

    def _match_pattern(self, pattern: ASTNode, value: TengwarValue, env: Environment) -> bool:
        """Try to match a pattern against a value, binding variables in env"""
        # Wildcard
        if isinstance(pattern, Symbol) and pattern.name == '_':
            return True

        # Literal matching
        if isinstance(pattern, IntLit):
            return isinstance(value, TengwarInt) and value.value == pattern.value
        if isinstance(pattern, FloatLit):
            return isinstance(value, TengwarFloat) and value.value == pattern.value
        if isinstance(pattern, StrLit):
            return isinstance(value, TengwarStr) and value.value == pattern.value
        if isinstance(pattern, BoolLit):
            return isinstance(value, TengwarBool) and value.value == pattern.value
        if isinstance(pattern, UnitLit):
            return isinstance(value, TengwarUnit)

        # Variable binding
        if isinstance(pattern, Symbol):
            env.set(pattern.name, value)
            return True
        if isinstance(pattern, HashId):
            env.set(pattern.hash, value)
            return True

        # Tuple pattern
        if isinstance(pattern, Tuple) and isinstance(value, TengwarTuple):
            if len(pattern.elements) != len(value.elements):
                return False
            for p, v in zip(pattern.elements, value.elements):
                if not self._match_pattern(p, v, env):
                    return False
            return True

        # Vector pattern
        if isinstance(pattern, Vector) and isinstance(value, TengwarVector):
            if len(pattern.elements) != len(value.elements):
                return False
            for p, v in zip(pattern.elements, value.elements):
                if not self._match_pattern(p, v, env):
                    return False
            return True

        return False

    # === EVAL ===

    def eval(self, node: ASTNode, env: Optional[Environment] = None) -> TengwarValue:
        if env is None:
            env = self.global_env

        if self.trace:
            print(f"  EVAL: {type(node).__name__}")

        # Literals
        if isinstance(node, IntLit):
            return TengwarInt(node.value)
        if isinstance(node, FloatLit):
            return TengwarFloat(node.value)
        if isinstance(node, StrLit):
            return TengwarStr(node.value)
        if isinstance(node, BoolLit):
            return TengwarBool(node.value)
        if isinstance(node, UnitLit):
            return TengwarUnit()

        # Identifiers
        if isinstance(node, Symbol):
            name = node.name
            # Dot indexing: s.1 → (nth s 1), s.0.name → chained access
            if '.' in name and not name.startswith('.') and not name.endswith('.'):
                parts = name.split('.')
                val = env.get(parts[0])
                for part in parts[1:]:
                    if part.isdigit():
                        idx = int(part)
                        if isinstance(val, TengwarTuple):
                            val = val.elements[idx]
                        elif isinstance(val, TengwarVector):
                            val = val.elements[idx]
                        elif isinstance(val, TengwarStr):
                            val = TengwarStr(val.value[idx])
                        else:
                            raise RuntimeError_(f"Cannot index into {type(val).__name__}")
                    elif isinstance(val, TengwarModule) and part in val.bindings:
                        val = val.bindings[part]
                    else:
                        raise RuntimeError_(f"Cannot access .{part} on {type(val).__name__}")
                return val
            return env.get(name)
        if isinstance(node, HashId):
            return env.get(node.hash)
        if isinstance(node, AddrRef):
            return env.lookup_addr(node.addr)

        # Lambda
        if isinstance(node, Lambda):
            param_names = [self._get_identifier_name(p) for p in node.params]
            return TengwarClosure(param_names, node.body, env)

        # Bind: expr → target
        if isinstance(node, Bind):
            value = self.eval(node.expr, env)
            if isinstance(node.target, AddrRef):
                # Content-address store
                addr = node.target.addr
                env.store(addr, value)
                # Also bind the addr as a name for convenience
                env.set(addr, value)
            elif isinstance(node.target, HashId):
                env.set(node.target.hash, value)
            elif isinstance(node.target, Symbol):
                env.set(node.target.name, value)
            elif isinstance(node.target, Tuple):
                # Destructuring bind
                if isinstance(value, TengwarTuple):
                    for pat, val in zip(node.target.elements, value.elements):
                        name = self._get_identifier_name(pat)
                        env.set(name, val)
                else:
                    raise RuntimeError_("Cannot destructure non-tuple")
            else:
                raise RuntimeError_(f"Invalid bind target: {type(node.target).__name__}")
            return value

        # Define
        if isinstance(node, Define):
            name = self._get_identifier_name(node.name)
            value = self.eval(node.value, env)
            env.set(name, value)
            # Also compute content address
            addr = '@' + content_hash(name)
            env.store(addr, value)
            return value

        # Conditional
        if isinstance(node, Cond):
            cond_val = self.eval(node.condition, env)
            if self._is_truthy(cond_val):
                return self.eval(node.then_branch, env)
            else:
                return self.eval(node.else_branch, env)

        # Match
        if isinstance(node, Match):
            value = self.eval(node.expr, env)
            for pattern, body in node.cases:
                match_env = env.child()
                if self._match_pattern(pattern, value, match_env):
                    return self.eval(body, match_env)
            raise RuntimeError_(f"No matching pattern for {repr(value)}")

        # Sequence
        if isinstance(node, Seq):
            result = TengwarUnit()
            for expr in node.exprs:
                result = self.eval(expr, env)
            return result

        # Parallel
        if isinstance(node, Parallel):
            with concurrent.futures.ThreadPoolExecutor() as executor:
                futures = [executor.submit(self.eval, expr, env) for expr in node.exprs]
                results = [f.result() for f in futures]
            return TengwarTuple(results)

        # Module
        if isinstance(node, Module):
            mod_env = env.child()
            for expr in node.body:
                self.eval(expr, mod_env)
            module = TengwarModule(node.name, dict(mod_env.bindings))
            if node.name:
                env.set(node.name, module)
            return module

        # Recurse
        if isinstance(node, Recurse):
            name = self._get_identifier_name(node.name)
            # Create a closure that references itself
            child_env = env.child()
            body_val = self.eval(node.body, child_env)
            if isinstance(body_val, TengwarClosure):
                body_val.name = name
                # Make closure recursive by binding name in its own env
                body_val.env.set(name, body_val)
                child_env.set(name, body_val)
            env.set(name, body_val)
            return body_val

        # Proof
        if isinstance(node, Proof):
            result = self.eval(node.assertion, env)
            if not self._is_truthy(result):
                raise ProofError(f"Proof obligation failed: {repr(result)}")
            return result

        # Mutate
        if isinstance(node, Mutate):
            name = self._get_identifier_name(node.name)
            value = self.eval(node.value, env)
            cell = TengwarMutableCell(value)
            env.set(name, cell)
            return cell

        # Tuple
        if isinstance(node, Tuple):
            elements = [self.eval(e, env) for e in node.elements]
            return TengwarTuple(elements)

        # Vector
        if isinstance(node, Vector):
            elements = [self.eval(e, env) for e in node.elements]
            return TengwarVector(elements)

        # Application
        if isinstance(node, Apply):
            func = self.eval(node.func, env)
            # Handle dot access on modules
            if isinstance(func, TengwarModule):
                # (module.field args...)
                raise RuntimeError_("Direct module call not supported; use dot access")

            args = [self.eval(a, env) for a in node.args]
            return self._call_function(func, args)

        # Binary ops
        if isinstance(node, BinOp):
            left = self.eval(node.left, env)
            right = self.eval(node.right, env)
            return self._eval_binop(node.op, left, right)

        # Unary ops
        if isinstance(node, UnOp):
            operand = self.eval(node.operand, env)
            return self._eval_unop(node.op, operand)

        # Program
        if isinstance(node, Program):
            result = TengwarUnit()
            for expr in node.body:
                result = self.eval(expr, env)
            return result

        raise RuntimeError_(f"Unknown node type: {type(node).__name__}")

    def _eval_binop(self, op: str, left: TengwarValue, right: TengwarValue) -> TengwarValue:
        # String concatenation with +
        if op == '+' and isinstance(left, TengwarStr):
            return TengwarStr(left.value + self._display(right))

        # Numeric operations
        if isinstance(left, (TengwarInt, TengwarFloat)) and isinstance(right, (TengwarInt, TengwarFloat)):
            lv, rv = left.value, right.value
            use_float = isinstance(left, TengwarFloat) or isinstance(right, TengwarFloat)
            wrap = TengwarFloat if use_float else TengwarInt

            if op == '+': return wrap(lv + rv)
            if op == '-': return wrap(lv - rv)
            if op == '*': return wrap(lv * rv)
            if op == '/':
                if rv == 0: raise RuntimeError_("Division by zero")
                return TengwarFloat(lv / rv) if use_float else TengwarInt(lv // rv)
            if op == '%': return wrap(lv % rv)
            if op == '=': return TengwarBool(lv == rv)
            if op == '!=': return TengwarBool(lv != rv)
            if op == '<': return TengwarBool(lv < rv)
            if op == '>': return TengwarBool(lv > rv)
            if op == '<=': return TengwarBool(lv <= rv)
            if op == '>=': return TengwarBool(lv >= rv)

        # Boolean operations
        if isinstance(left, TengwarBool) and isinstance(right, TengwarBool):
            if op == '&': return TengwarBool(left.value and right.value)
            if op == '|': return TengwarBool(left.value or right.value)

        # Equality on any type
        if op == '=': return TengwarBool(left == right)
        if op == '!=': return TengwarBool(left != right)

        raise RuntimeError_(f"Invalid operation: {repr(left)} {op} {repr(right)}")

    def _eval_unop(self, op: str, operand: TengwarValue) -> TengwarValue:
        if op == '!' and isinstance(operand, TengwarBool):
            return TengwarBool(not operand.value)
        if op == '-' and isinstance(operand, TengwarInt):
            return TengwarInt(-operand.value)
        if op == '-' and isinstance(operand, TengwarFloat):
            return TengwarFloat(-operand.value)
        raise RuntimeError_(f"Invalid unary operation: {op} {repr(operand)}")

    def run(self, program: Program) -> TengwarValue:
        """Run a parsed program"""
        return self.eval(program, self.global_env)

    def run_source(self, source: str) -> TengwarValue:
        """Lex, parse, and run source code"""
        from .lexer import tokenize
        from .parser import parse
        tokens = tokenize(source)
        ast = parse(tokens)
        return self.run(ast)
