"""Closed reader for AutoPV's pinned flat PyVEX display format."""

import re
from irsb import ARCH, C, E, S, vex, k

# Exact operand and result types are also checked on the materialized objects.
BINARY = dict(
    Add64="INT_ADD",
    Sub64="INT_SUB",
    Mul64="INT_MULT",
    And64="INT_AND",
    Or64="INT_OR",
    Xor64="INT_XOR",
    Shl64="INT_LEFT",
    Shr64="INT_RIGHT",
    CmpNE64="INT_NOTEQUAL",
    CmpEQ64="INT_EQUAL",
    CmpLT64U="INT_LESS",
)
UNARY = {
    "64to8": "SUBPIECE",
    "8Uto64": "INT_ZEXT",
    "1Uto64": "INT_ZEXT",
    "Not64": "INT_NEGATE",
}


def atom(s):
    if re.fullmatch(r"t[0-9]+", s):
        return E.RdTmp(int(s[1:]))
    if re.fullmatch(r"0x[0-9a-f]{16}", s):
        return k(int(s, 16))
    if re.fullmatch(r"0x[0-9a-f]{2}", s):
        return E.Const(C.U8(int(s, 16)))
    raise ValueError(f"unsupported atom {s}")


def expression(s):
    if "(" not in s:
        return atom(s)
    name, tail = s.split("(", 1)
    if not tail.endswith(")"):
        raise ValueError(s)
    body = tail[:-1]
    if name == "GET:I64":
        return E.Get(ARCH.registers[body][0], "Ity_I64")
    args = list(map(atom, body.split(",")))
    if name == "LDle:I8" and len(args) == 1:
        return E.Load("Iend_LE", "Ity_I8", args[0])
    if name == "ITE" and len(args) == 3:
        # PyVEX constructor takes false before true; display uses true first.
        return E.ITE(args[0], args[2], args[1])
    if name in UNARY and len(args) == 1:
        return E.Unop("Iop_" + name, args)
    if name in BINARY and len(args) == 2:
        return E.Binop("Iop_" + name, args)
    raise ValueError(f"unsupported expression {s}")


def statement(s):
    if m := re.fullmatch(r"t(\d+) = (.+)", s):
        return S.WrTmp(int(m[1]), expression(m[2]))
    if m := re.fullmatch(r"PUT\((\w+)\) = (.+)", s):
        return S.Put(atom(m[2]), ARCH.registers[m[1]][0])
    if m := re.fullmatch(r"STle\((.+)\) = (.+)", s):
        return S.Store(atom(m[1]), atom(m[2]), "Iend_LE")
    if m := re.fullmatch(
        r"if \((.+)\) \{ PUT\(rip\) = (0x[0-9a-f]+); Ijk_Boring \}", s
    ):
        return S.Exit(atom(m[1]), C.U64(int(m[2], 16)), "Ijk_Boring", ARCH.ip_offset)
    raise ValueError(f"unsupported statement {s}")


def read_block(addr, text):
    lines = text.splitlines()
    types = vex.IRTypeEnv(ARCH)
    for item in lines[1].split():
        _, ty = item.split(":")
        if ty not in ("Ity_I1", "Ity_I8", "Ity_I64"):
            raise ValueError(ty)
        types.add(ty)
    code = [S.IMark(addr, 1, 0)]
    code.extend(statement(line.split(" | ", 1)[1]) for line in lines[4:-2])
    nxt = atom(lines[-2].split(" = ", 1)[1].split(";")[0])
    b = vex.IRSB.empty_block(
        ARCH, addr, statements=code, nxt=nxt, tyenv=types, jumpkind="Ijk_Boring"
    )
    # Includes statement numbering, mark, types, jump kind and all punctuation.
    if str(b) != text:
        raise ValueError(f"noncanonical IRSB listing at {addr:#x}")
    return b
