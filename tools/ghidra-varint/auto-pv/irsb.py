"""Lower AutoPV output to flat AMD64 IRSBs. No source opcodes are decoded here."""
import multiprocessing

import archinfo
import pyvex as vex
from pyvex import expr as E, stmt as S, const as C, pvc

ARCH = archinfo.ArchAMD64()
MASK = (1 << 64) - 1
FLAGS = dict(cf="r10", of_="r11", sf="r12", zf="r13", pf="r14")
REGS = {r: ARCH.registers[FLAGS.get(r, r)][0]
        for r in ["rax", "rcx", "rdx", "rdi", "rsi", "rsp", "r8", "r9", *FLAGS]}
ALIASES = dict(eax="rax", ecx="rcx", edx="rdx", esi="rsi", r8d="r8", r9d="r9")
LOW = dict(al="rax", cl="rcx", dl="rdx", sil="rsi", r8b="r8")


class Fault(Exception):
    """Observable Codec diagnostic."""


def k(x):
    return E.Const(C.U64(x))


class Builder:
    def __init__(self, addr, label):
        self.label = label
        self.addr = addr
        self.types = vex.IRTypeEnv(ARCH)
        self.code = [S.IMark(addr, 1, 0)]
        self.unique = {}
        self.env = []

    def bind(self, e):
        i = self.types.add(e.result_type(self.types))
        self.code.append(S.WrTmp(i, e))
        return E.RdTmp(i)

    def op(self, name, *args):
        ctor = E.Unop if len(args) == 1 else E.Binop
        return self.bind(ctor("Iop_" + name, list(args)))

    def mask(self, x, n):
        return x if n == 8 else self.op("And64", x, k((1 << (8*n)) - 1))

    def get(self, cell):
        match cell:
            case {"k": {"bytes": n, "value": x}}:
                if n not in (1, 4, 8) or x >= 1 << (8*n):
                    raise Fault("badWidth")
                return k(x)
            case {"u": {"offset": i, "bytes": n}}:
                if i not in self.unique:
                    raise Fault("undefinedTemp")
                size, x = self.unique[i]
                if n != size:
                    raise Fault("badWidth")
                return x
            case "RIP":
                raise Fault("unsupported")
        r = "of_" if cell == "OF" else cell.lower()
        full = ALIASES.get(r, LOW.get(r, r))
        x = self.bind(E.Get(REGS[full], "Ity_I64"))
        return self.mask(x, 4 if r in ALIASES else 1 if r in LOW else 8)

    def put(self, cell, x):
        match cell:
            case {"k": _}:
                raise Fault("badOperand")
            case {"u": {"offset": i, "bytes": n}}:
                if i % 8 or n not in (1, 4, 8):
                    raise Fault("badWidth")
                self.unique[i] = n, x
                return
        r = "of_" if cell == "OF" else cell.lower()
        if r in LOW or r in ("rsp", "rip"):
            raise Fault("unsupported")
        if r in ALIASES:
            r = ALIASES[r]
            high = self.op("And64", self.get(r.upper()), k(0xffffffff00000000))
            x = self.op("Or64", high, x)
        self.code.append(S.Put(x, REGS[r]))

    def boolean(self, cmp, a, b):
        return self.op("1Uto64", self.op(cmp, a, b))

    def unary(self, name, dst, n, a):
        if name in ("COPY", "INT_ZEXT"):
            return a
        if name == "BOOL_NEGATE":
            return self.boolean("CmpEQ64", a, k(0))
        if name == "INT_SEXT":
            if dst not in (1, 4, 8):
                # The generated put must reject this destination.
                return a
            sign = k(1 << (8*n - 1))
            return self.mask(self.op("Sub64", self.op("Xor64", a, sign), sign), dst)
        if name == "POPCOUNT":
            # Parallel pairwise addition in successively wider lanes.
            for shift in (1, 2, 4, 8, 16, 32):
                m = k(MASK // ((1 << shift) + 1))
                hi = self.op("Shr64", a, E.Const(C.U8(shift)))
                a = self.op("Add64", self.op("And64", a, m), self.op("And64", hi, m))
            return a
        raise ValueError(name)

    def binary(self, name, n, a, b):
        op = self.op
        simple = dict(INT_ADD="Add64", INT_SUB="Sub64", INT_MULT="Mul64",
                      INT_AND="And64", INT_OR="Or64", INT_XOR="Xor64")
        cmp = dict(INT_EQUAL="CmpEQ64", INT_NOTEQUAL="CmpNE64", INT_LESS="CmpLT64U")
        if name in simple:
            return self.mask(op(simple[name], a, b), n)
        if name in cmp:
            return self.boolean(cmp[name], a, b)
        if name == "BOOL_OR":
            return self.boolean("CmpNE64", op("Or64", a, b), k(0))
        if name in ("INT_LEFT", "INT_RIGHT"):
            valid = op("CmpLT64U", b, k(8*n))
            count = op("64to8", op("And64", b, k(63)))
            x = op("Shl64" if name == "INT_LEFT" else "Shr64", a, count)
            return self.bind(E.ITE(valid, k(0), self.mask(x, n)))
        sign = k(1 << (8*n - 1))
        if name == "INT_SLESS":
            return self.boolean("CmpLT64U", op("Xor64", a, sign), op("Xor64", b, sign))
        sub = name == "INT_SBORROW"
        result = self.mask(op("Sub64" if sub else "Add64", a, b), n)
        if name == "INT_CARRY":
            return self.boolean("CmpLT64U", result, a)
        if name in ("INT_SCARRY", "INT_SBORROW"):
            different = op("Xor64", a, b)
            test = different if sub else op("Xor64", different, sign)
            overflow = op("And64", op("And64", test, sign), op("Xor64", a, result))
            return self.boolean("CmpNE64", overflow, k(0))
        raise ValueError(name)

    def expr(self, e):
        match e:
            case {"get": {"cell": cell}}:
                return self.get(cell)
            case {"tmp": {"index": i}}:
                if i >= len(self.env):
                    raise Fault("undefinedTemp")
                return self.env[-1-i]
            case {"un": {"op": name, "outBytes": dst, "inBytes": n, "x": x}}:
                return self.unary(name, dst, n, self.expr(x))
            case {"bin": {"op": name, "bytes": n, "x": x, "y": y}}:
                return self.binary(name, n, self.expr(x), self.expr(y))
        raise ValueError(e)

    def body(self, body, ft):
        for row in body:
            ((tag, s),) = row.items()
            if tag == "check":
                if not s["ok"]:
                    raise Fault("badWidth")
            elif tag == "wrTmp":
                self.env.append(self.expr(s["value"]))
            elif tag == "put":
                self.put(s["cell"], self.expr(s["value"]))
            elif tag == "load8":
                addr = self.expr(s["address"])
                x = self.bind(E.Load("Iend_LE", "Ity_I8", addr))
                self.env.append(self.op("8Uto64", x))
            elif tag == "storeLE":
                addr, x = self.expr(s["address"]), self.expr(s["value"])
                if s["bytes"] == 1:
                    x = self.op("64to8", x)
                elif s["bytes"] != 8:
                    raise Fault("badWidth")
                self.code.append(S.Store(addr, x, "Iend_LE"))
            elif tag == "exit":
                guard = self.op("CmpNE64", self.expr(s["guard"]), k(0))
                self.code.append(S.Exit(guard, C.U64(self.label(s["taken"])),
                                        "Ijk_Boring", ARCH.ip_offset))
            elif tag == "fall":
                return ft
            elif tag == "ret":
                return "done"
            elif tag == "jump":
                return s["pc"]
            elif tag == "trap":
                raise Fault("unsupported")
            else:
                raise ValueError(tag)
        raise ValueError(body)

    def build(self, block):
        b = self._build(block)
        check(b)
        return b

    def _build(self, block):
        try:
            dest = self.body(block["body"], block["address"] + block["length"])
        except Fault as fault:
            dest = fault.args[0]
        b = vex.IRSB.empty_block(ARCH, self.addr, statements=self.code,
                                 nxt=k(self.label(dest)), tyenv=self.types,
                                 jumpkind="Ijk_Boring")
        return b


def _check_native(b):
    if not b.typecheck():
        raise ValueError("IRSB typecheck failed")
    c = pvc.emptyIRSB()
    for ty in b.tyenv.types:
        pvc.newIRTemp(c.tyenv, getattr(pvc, ty))
    def convert(e):
        if isinstance(e, E.Const):
            ctor = pvc.IRConst_U64 if e.con.size == 64 else pvc.IRConst_U8
            return pvc.IRExpr_Const(ctor(e.con.value))
        if isinstance(e, (E.Binop, E.Unop)):
            ctor = pvc.IRExpr_Binop if isinstance(e, E.Binop) else pvc.IRExpr_Unop
            return ctor(getattr(pvc, e.op), *map(convert, e.args))
        if isinstance(e, E.ITE):
            return pvc.IRExpr_ITE(convert(e.cond), convert(e.iftrue), convert(e.iffalse))
        if isinstance(e, E.Load):
            return pvc.IRExpr_Load(pvc.Iend_LE, pvc.Ity_I8, convert(e.addr))
        return E.IRExpr._to_c(e)

    for s in b.statements:
        if isinstance(s, S.IMark):
            t = pvc.IRStmt_IMark(s.addr, s.len, s.delta)
        elif isinstance(s, S.WrTmp):
            t = pvc.IRStmt_WrTmp(s.tmp, convert(s.data))
        elif isinstance(s, S.Put):
            t = pvc.IRStmt_Put(s.offset, convert(s.data))
        elif isinstance(s, S.Store):
            t = pvc.IRStmt_Store(pvc.Iend_LE, convert(s.addr), convert(s.data))
        elif isinstance(s, S.Exit):
            t = pvc.IRStmt_Exit(convert(s.guard), pvc.Ijk_Boring,
                                 pvc.IRConst_U64(s.dst.value), s.offsIP)
        else:
            raise ValueError(s)
        pvc.addStmtToIRSB(c, t)
    c.next = convert(b.next)
    c.jumpkind = pvc.Ijk_Boring
    c.offsIP = b.offsIP
    pvc.sanityCheckIRSB(c, b"AutoPV", 1, pvc.Ity_I64)


# LibVEX allocates the C IR in a process-local arena. Validate complete
# blocks in short-lived children, without serializing or rebuilding the IR.
_BATCH_STATEMENTS = 8192


def _validate_batch(blocks, completed):
    for b in blocks:
        _check_native(b)
    completed.value = True


def _check_batch(blocks):
    ctx = multiprocessing.get_context("fork")
    completed = ctx.RawValue("b", False)
    worker = ctx.Process(target=_validate_batch, args=(blocks, completed))
    worker.start()
    try:
        worker.join()
        if worker.exitcode != 0 or not completed.value:
            raise ValueError(f"IRSB validation failed (child exit {worker.exitcode})")
    finally:
        if worker.is_alive():
            worker.terminate()
            worker.join()
        worker.close()


def check(b):
    _check_batch([b])


def lower(blocks, pc):
    """Return actual pyvex.IRSB objects, relocation table and entry address."""
    labels = {}

    def label(dest):
        return labels.setdefault(dest, 0x1000 + len(labels))

    entry = label(pc)
    code = {}
    batch = []
    size = 0
    for block in blocks:
        addr = label(block["address"])
        if addr not in code:
            b = Builder(addr, label)._build(block)
            if batch and size + len(b.statements) > _BATCH_STATEMENTS:
                _check_batch(batch)
                batch = []
                size = 0
            batch.append(b)
            size += len(b.statements)
            code[addr] = b
    if batch:
        _check_batch(batch)
    return code, {v: key for key, v in labels.items()}, entry
