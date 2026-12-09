"""Partial evaluation of the *pinned* unoptimized Sail C output.

This is a trusted extractor for a small reached fragment, not a C interpreter
for arbitrary programs. There are no opcode or x86 arithmetic rules here.
Only integer constants, bit wiring and a residual zero test escape to Lean.
"""

import hashlib
import operator
import re
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from pycparser import __version__, c_ast as ast, c_parser


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@dataclass(frozen=True)
class Symbol:
    # Little-endian wires, each a constant, a (name, index) or a zero test.
    wires: tuple

    def __bool__(self):
        raise ValueError("symbolic control")


@dataclass(frozen=True)
class Zero:
    word: Symbol

    def __bool__(self):
        raise ValueError("symbolic control")


def variable(name, width):
    return Symbol(tuple((name, i) for i in range(width)))


def split(x, n):
    if isinstance(x, Symbol):
        return (x.wires + (0,) * n)[:n]
    return tuple((x >> i) & 1 for i in range(n))


def pack(wires):
    if all(isinstance(b, int) for b in wires):
        return sum(b << i for i, b in enumerate(wires))
    end = len(wires)
    while wires[end - 1] == 0:
        end -= 1
    return Symbol(wires[:end])


@dataclass(frozen=True)
class Bits:
    n: int
    x: int | Symbol

    def __post_init__(self):
        require(0 <= self.n <= 512, "invalid width")
        require(0 <= self.x < 2**self.n if isinstance(self.x, int)
                else len(self.x.wires) <= self.n, "out of range")


def slice_bits(n, x, i=0):
    if isinstance(x, Undefined):
        require((n, i) == (1, 0), "undefined projection")
        return Bits(1, variable(f"undef{x.index}", 1))
    require(i >= 0 and 0 <= n <= 512, "invalid slice")
    if isinstance(x, Symbol):
        return Bits(n, pack(split(x, i + n)[i:]))
    return Bits(n, (x >> i) % 2**n)


def signed(b):
    if isinstance(b.x, Symbol):
        require(len(b.x.wires) < b.n, "unknown sign")
        return b.x
    return b.x if b.x < 2**(b.n - 1) else b.x - 2**b.n


def eq(x, y):
    if isinstance(x, Symbol) and isinstance(y, int) and y == 0:
        return Zero(x)
    require(isinstance(x, (int, str)) and isinstance(y, type(x)), ("equality", x, y))
    return x == y


def eq_bits(a, b):
    require(a.n == b.n, "bitvector equality width")
    return eq(a.x, b.x)


def shift(x, n):
    require(isinstance(n, int) and n >= 0, "invalid shift")
    return pack(x.wires[n:]) if isinstance(x, Symbol) else x >> n


def resize(b, n, mode):
    require(n <= b.n if mode == "truncate" else n >= b.n, "invalid resize")
    return slice_bits(n, signed(b) if mode == "signed" else b.x)


def fixed(b, direction):
    require(direction is True and b.n <= 64, "fixed width conversion")
    return b


def lt(x, y):
    if isinstance(x, Symbol):
        require(isinstance(y, int) and (y <= 0 or y >= 2**len(x.wires)), "unknown bound")
        return y > 0
    if isinstance(y, Symbol):
        require(x < 0 or x >= 2**len(y.wires) - 1, "unknown bound")
        return x < 0
    return x < y


def update(b, hi, lo, v):
    require(0 <= lo <= hi < b.n and hi - lo + 1 == v.n, "invalid update")
    wires = split(b.x, b.n)
    return Bits(b.n, pack(wires[:lo] + split(v.x, v.n) + wires[hi + 1:]))


def subrange(b, hi, lo):
    require(0 <= lo <= hi < b.n, "invalid subrange")
    return slice_bits(hi - lo + 1, b.x, lo)


def shrink(x):
    if isinstance(x, Symbol) and len(x.wires) < 64:
        return x
    require(isinstance(x, int) and -2**63 <= x < 2**63, ("machine int conversion", str(x)[:64]))
    return x


def tokens(text):
    return (text,) if isinstance(text, str) else text


# Primitive interface in the release's lib/sail.{h,c}. All other calls
# must have a body in oracle.c. Arithmetic over symbols is deliberately sparse.
DIRECT = {
    "CONVERT_OF_sbits_fbits": lambda x, n, d: fixed(Bits(n, x), d),
    "CONVERT_OF_sbits_lbits": fixed,
    "bitvector_access": lambda b, i: subrange(b, i, i).x,
    "eq_int": eq, "eq_bool": eq,
    "eq_bits": eq_bits,
    "lt": lt, "gt": lambda a, b: lt(b, a),
    "lteq": lambda a, b: not lt(b, a), "gteq": lambda a, b: not lt(a, b),
    "not": operator.not_,
    "CONVERT_OF_mach_int_sail_int": shrink,
    "CONVERT_OF_fbits_lbits": lambda b, d: fixed(b, d).x,
    "INT64_C": shrink, "UINT64_C": int,
}
OUT = {
    # Keep symbolic log values as typed tokens up to the output sink.
    "string_of_lbits": lambda b: (b,),
    "dec_str": lambda n: (n,),
    "concat_str": lambda a, b: tokens(a) + tokens(b),
    "CONVERT_OF_lbits_sbits": fixed,
    "CONVERT_OF_sail_int_mach_int": shrink,
    "CONVERT_OF_lbits_fbits": lambda x, n, d: fixed(Bits(n, x), d),
    "add_int": operator.add, "sub_int": operator.sub, "mult_int": operator.mul,
    "neg_int": operator.neg, "pow2": lambda n: 1 << n,
    "shr_int": shift,
    "sail_unsigned": lambda b: b.x, "sail_signed": signed,
    "get_slice_int": slice_bits, "zeros": lambda n: Bits(n, 0),
    "length_lbits": lambda b: b.n,
    "sail_truncate": lambda b, n: resize(b, n, "truncate"),
    "zero_extend": lambda b, n: resize(b, n, "unsigned"),
    "sign_extend": lambda b, n: resize(b, n, "signed"),
    "vector_subrange_lbits": subrange, "vector_update_subrange_lbits": update,
    "add_bits_int": lambda b, i: slice_bits(b.n, b.x + i),
    "and_bits": lambda a, b: Bits(a.n, a.x & b.x),
}


# Sail emits value copies for records and a first out-parameter for heap
# values. Keep records persistent so a C assignment never aliases a field.
class Ref:
    def __init__(self, env, key, parent=None, read_only=False):
        self.read_only = read_only
        self.env = env
        self.key = key
        self.parent = parent

    def get(self):
        d = self.parent.get() if self.parent else self.env
        return d[self.key]

    def put(self, x):
        require(not self.read_only, ("write to profile register", self.key))
        if self.parent:
            self.parent.put({**self.parent.get(), self.key: x})
        else:
            self.env[self.key] = x


def flatten(body):
    """Linearize structured branches and keep generated goto labels."""
    code, labels = [], {}

    def visit(node):
        if isinstance(node, ast.Compound):
            for n in node.block_items or []:
                visit(n)
        elif isinstance(node, ast.If):
            branch = len(code)
            code.append(None)
            visit(node.iftrue)
            jump = len(code)
            code.append(None)
            if node.iffalse:
                visit(node.iffalse)
            code[branch] = (node.cond, jump + 1, len(code))
            code[jump] = len(code)
        elif isinstance(node, ast.For):
            index, = node.init.decls
            visit(index)
            start = len(code)
            code.append(None)
            visit(node.stmt)
            visit(node.next)
            code.append(start)
            code[start] = (node.cond, len(code), len(code))
        elif isinstance(node, ast.Label):
            labels[node.name] = len(code)
            visit(node.stmt)
        elif not isinstance(node, ast.EmptyStatement):
            code.append(node)

    visit(body)
    return code, labels


# Allocation and copy helpers on the reached value types only.
MANAGED = {"lbits", "sail_int", "sail_string", "zoptionzIRprefixeszK", "zoptionzIizK",
           "ztuple_z8z5bvzCz0z5i64zCz0z5bv64z9", "ztuple_z8z5izCz0z5bv64zCz0z5i64z9",
           "zz5vecz8z5i64z9", "zz5vecz8z5boolz9"}


class Model:
    def __init__(self, directory):
        require(__version__ == "3.00" or __version__ == "3.0", "pycparser version")
        for line in Path(__file__).with_name("generated.sha256").read_text().splitlines():
            digest, name = line.split()
            require(hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest, name)
        self.constants = {"UNIT": 0, "true": True, "false": False}
        for variants in re.findall(r"^enum \w+ \{ (.*?) \};", (directory / "oracle.h").read_text(), re.M):
            for i, name in enumerate(variants.split(", ")):
                self.constants[name] = i
        text = (directory / "oracle.c").read_text()
        self.bodies = {m[1]: m[0] for m in re.finditer(
            r"^[\w ]+ (z\w+)\([^()\n]*\)\n\{.*?^\}", text, re.S | re.M)}
        self.regs = {}
        self.calls = set()
        self.reads = []
        self.logs = []
        self.choices = 0

    @cache
    def parse(self, name):
        source = self.bodies[name]
        types = "zz5listz8z5stringz9 unit zz5vecz8z5i64z9 zz5vecz8z5boolz9 lbits sbits sail_int uint64_t int64_t bool sail_string const_sail_string"
        prefix = "".join(f"typedef int {t};\n" for t in types.split())
        source = re.sub(r"/\*.*?\*/", "", source, flags=re.S)
        source = re.sub(r"\b(COPY|CREATE|KILL|CONVERT_OF|EQUAL)\((\w+)(?:, (\w+))?\)",
                        lambda m: "_".join(filter(None, m.groups())), source)
        source = re.sub(r"\b0b[01]+", lambda m: str(int(m[0], 2)), source)
        f = c_parser.CParser().parse(prefix + source, filename=name).ext[-1]
        params = [p.name for p in f.decl.type.args.params]
        return params, *flatten(f.body)

    def call(self, name, *a):
        if name in DIRECT:
            return DIRECT[name](*a)
        if name in OUT:
            a[0].put(OUT[name](*a[1:]))
            return
        op, _, type_name = name.partition("_")
        if type_name in MANAGED and op in ("CREATE", "KILL"):
            a[0].put({})
            return
        if type_name in MANAGED and op == "COPY":
            a[0].put(a[1])
            return
        if name in {"zNonezIizK", "zNonezIRprefixeszK", "zSomezIRprefixeszK"}:
            a[0].put({"kind": self.constants["Kind_" + name], "variants": {name: a[1]}})
            return
        if name.startswith("internal_vector_init_zz5vec"):
            a[0].put({"len": a[1]})
            return
        if name.startswith("internal_vector_update_zz5vec"):
            require(0 <= a[2] < a[1]["len"], "vector update bounds")
            a[0].put({**a[1], a[2]: a[3]})
            return
        if name.startswith("vector_access_zz5vec"):
            return a[0][a[1]]
        if name == "sail_assert":
            require(a[0] is True, a[1])
            return 0
        if name == "print_endline":
            self.logs.append(a[0])
            return 0
        if name == "oracle_read":
            addr, kind = a
            self.reads.append((kind, addr))
            return self.memory[kind][addr]
        if name == "undefined_nat":
            # Only extraction of the low bit is permitted.
            self.choices += 1
            a[0].put(Undefined(self.choices))
            return
        if name == "zlogcount_int" and isinstance(a[1], Symbol):
            require(len(a[1].wires) <= 8, "logcount domain")
            require(not self.parity_used, "multiple symbolic logcounts")
            self.parity_used = True
            a[0].put(self.parity)
            return
        require(not name.startswith(("zx86_fault", "zx86_model_error")), name)
        require(name in self.bodies, ("unsupported call", name))
        self.calls.add(name)
        if name == "zlog_memory_read":
            before = self.regs.copy(), self.choices, len(self.reads), len(self.logs)
            result = self.execute(name, a)
            require(result == 0 and before == (
                self.regs, self.choices, len(self.reads), len(self.logs) - 1), "log feedback")
            return result
        return self.execute(name, a)

    def execute(self, name, args):
        params, code, labels = self.parse(name)
        env = dict(zip(params, args, strict=True))
        declared = {}

        def ref(e):
            if isinstance(e, ast.ID):
                if e.name in env:
                    return Ref(env, e.name)
                require(e.name in self.regs, ("unknown register", name, e.name))
                return Ref(self.regs, e.name, read_only=e.name not in
                           {"zrip", "zrsp", "zrdi", "zrax", "zrflags"})
            if isinstance(e, ast.ArrayRef):
                require(e.name.field.name == "data", "array")
                return Ref(None, value(e.subscript), ref(e.name.name))
            if isinstance(e, ast.StructRef):
                parent = ref(e.name) if e.type == "." else value(e.name)
                return Ref(None, e.field.name, parent)
            if isinstance(e, ast.UnaryOp) and e.op == "*":
                return value(e.expr)
            raise ValueError((name, e))

        def value(e):
            if isinstance(e, ast.Constant):
                if e.type == "string":
                    return e.value[1:-1]
                return int(e.value, 0)
            if isinstance(e, ast.ID) and e.name in self.constants:
                return self.constants[e.name]
            if isinstance(e, ast.FuncCall):
                return self.call(e.name.name, *(value(x) for x in e.args.exprs))
            if isinstance(e, ast.UnaryOp):
                if e.op == "&":
                    return ref(e.expr)
                if e.op == "!":
                    return not value(e.expr)
                if e.op == "-":
                    return -value(e.expr)
            if isinstance(e, ast.BinaryOp):
                x, y = value(e.left), value(e.right)
                return {"==": eq, "!=": lambda x, y: not eq(x, y),
                        "<": operator.lt, ">": operator.gt, "+": operator.add}[e.op](x, y)
            return ref(e).get()

        pc = 0
        while pc < len(code):
            node = code[pc]
            pc += 1
            if isinstance(node, int):
                pc = node
            elif isinstance(node, tuple):
                cond, other, end = node
                test = value(cond)
                if isinstance(test, Zero):
                    # Residualize just a pair of literal assignments to one local.
                    yes, no = code[pc], code[other]
                    require(other == pc + 2 and end == other + 1 and
                            isinstance(yes, ast.Assignment) and isinstance(no, ast.Assignment) and
                            yes.op == no.op == "=" and yes.lvalue.name == no.lvalue.name and
                            yes.lvalue.name in env and literal(yes.rvalue) == 1 and
                            literal(no.rvalue) == 0, ("unsupported symbolic branch", name))
                    ref(yes.lvalue).put(Symbol((test,)))
                    pc = end
                else:
                    require(isinstance(test, bool), ("unknown condition", name))
                    if not test:
                        pc = other
            elif isinstance(node, ast.Goto):
                pc = labels[node.name]
            elif isinstance(node, ast.Return):
                return value(node.expr) if node.expr else None
            elif isinstance(node, ast.Decl):
                require(node.name not in self.regs and (node.name not in env or declared.get(node.name) == pc),
                        ("shadow", name, node.name))
                declared[node.name] = pc
                env[node.name] = value(node.init) if node.init else {}
            elif isinstance(node, ast.UnaryOp) and node.op == "p++":
                ref(node.expr).put(value(node.expr) + 1)
            elif isinstance(node, ast.Assignment):
                require(node.op == "=", node.op)
                ref(node.lvalue).put(value(node.rvalue))
            elif isinstance(node, ast.FuncCall):
                value(node)
            else:
                raise ValueError((name, type(node)))


def literal(e):
    require(isinstance(e, ast.FuncCall) and e.name.name == "UINT64_C" and
            len(e.args.exprs) == 1 and isinstance(e.args.exprs[0], ast.Constant), "non-literal")
    return int(e.args.exprs[0].value, 0)


@dataclass(frozen=True)
class Undefined:
    index: int

    def __bool__(self):
        raise ValueError("undefined control")
