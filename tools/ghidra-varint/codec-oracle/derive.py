"""Specialize the pinned Sail C evaluator over finite codec input domains.

No p-code, expected instruction path, successor or result is an input.
"""
from dataclasses import dataclass
from itertools import repeat
from pathlib import Path
import hashlib
import json
import operator
import sys

from extract import PROFILE
import specialize as sp
from specialize import Bits, require


class RegisterRef(sp.Ref):
    def __init__(self, env, key, parent=None, read_only=False):
        super().__init__(env, key, parent, read_only and key not in {"zrsi", "zrdx", "zrcx"})


# Install the register whitelist in this process only.
sp.Ref = RegisterRef
PROFILE = dict(PROFILE, zseg_visibles={1: 0, 3: 0}, zseg_hidden_attrs={1: 512, 3: 0})


@dataclass(eq=False)
class Column:
    values: tuple

    def __bool__(self):
        raise ValueError("unhandled symbolic control")

    def __repr__(self):
        return f"Column({len(self.values)})"


class Split(Exception):
    pass


def pack(values):
    xs = tuple(values)
    if all(v == xs[0] for v in xs):
        return xs[0]
    if isinstance(xs[0], bool):
        raise Split(xs)
    return Column(xs)


def lift(f, *args):
    lengths = {len(a.values) for a in args if isinstance(a, Column)}
    if not lengths:
        return f(*args)
    require(len(lengths) == 1, "misaligned domains")
    return pack(map(f, *(a.values if isinstance(a, Column) else repeat(a) for a in args)))


def columns(x, size):
    return x.values if isinstance(x, Column) else (x,) * size


def combine(a, b):
    require(a.n == b.n, "or_bits width")
    return Bits(a.n, a.x | b.x)


direct = dict(sp.DIRECT,
              CONVERT_OF_fbits_sbits=lambda b, d: sp.fixed(b, d).x,
              CONVERT_OF_sbits_fbits=lambda x, n, d: sp.fixed(Bits(n, x), d),
              update_fbits=lambda x, i, b: sp.update(Bits(64, x), i, i, Bits(1, b)).x)
out = dict(sp.OUT, or_bits=combine, shl_int=operator.lshift,
           replicate_bits=lambda b, n: Bits(b.n * n, sp.pack(sp.split(b.x, b.n) * n)),
           append=lambda a, b: Bits(a.n + b.n, sp.pack(sp.split(b.x, b.n) + sp.split(a.x, a.n))))
scalar_eq = sp.eq
sp.eq = lambda x, y: lift(scalar_eq, x, y)


class Model(sp.Model):
    def __init__(self, directory):
        super().__init__(directory)
        self.regs = {"have_exception": False}
        self.counts = {}
        self.memory = {}
        for x in range(256):
            p = RegisterRef({}, 0)
            self.call("zlogcount_int", p, x)
            require(self.regs == {"have_exception": False} and not self.reads and not self.choices,
                    "impure population count")
            self.counts[x] = p.get()

    def call(self, name, *a):
        if name in direct:
            return lift(direct[name], *a)
        if name in out:
            a[0].put(lift(out[name], *a[1:]))
            return
        if name == "zlogcount_int" and isinstance(a[1], Column):
            a[0].put(lift(self.counts.__getitem__, a[1]))
            return
        if name == "oracle_read":
            addr, kind = a
            value = super().call(name, *a)
            self.ops.append((kind, addr, value))
            return value
        if name == "platform_write_mem_ea":
            require(self.pending is None and a[0] == self.constants["zWrite_plain"] and
                    a[1] == a[2].n == 64 and a[3] == 1, "write address")
            self.pending = a
            return 0
        if name == "platform_write_mem":
            require(self.pending == a[:-1] and lift(lambda b: b.n, a[-1]) == 8, "write data")
            addr, value = a[2].x, lift(lambda b: b.x, a[-1])
            self.memory[":R"][addr] = value
            self.ops.append((":W", addr, value))
            self.pending = None
            return True
        if name == "zlog_memory_write":
            # logging.sail only prints the address and value. Record at the write itself.
            return 0
        return super().call(name, *a)


def run(m, image, kind, domain):
    get = kind.startswith("get")
    m.regs = dict(PROFILE, zrip=272 if get else 192, zrsp=72, zrdi=16,
                  zrsi=32 if get else pack(domain), zrax=0, zrdx=0, zrcx=0, zrflags={"zbits": 0})
    data = dict(enumerate((4096).to_bytes(8, "little"), 72))
    if kind == "get1":
        data[16] = pack(domain)
    if kind == "get2":
        data[16] = pack(128 + (i >> 7) for i in domain)
        data[17] = pack(i & 127 for i in domain)
    m.memory = {":X": dict(enumerate(image)), ":R": data}
    m.choices = 0
    m.pending = None
    rows = []
    for _ in range(16):
        pc = m.regs["zrip"]
        m.ops = []
        m.calls.clear()
        m.reads.clear()
        require(m.call("zx86_fetch_decode_execute", 0) == 0, "unfinished step")
        require(all(m.regs[k] == v for k, v in PROFILE.items()) and m.pending is None, "status")
        fetch = [v for k, a, v in m.ops if k == ":X"]
        require(fetch and m.ops[:len(fetch)] == [(":X", pc+i, v) for i, v in enumerate(fetch)],
                "noncontiguous fetch")
        ret = "zx86_ret" in m.calls
        window = list(image[pc:pc+15])
        require(fetch == window[:len(fetch)], "fetch outside window")
        rows.append((pc, fetch, window, m.regs["zrip"], m.regs["zrsp"], ret, m.ops[len(fetch):]))
        if ret:
            return rows, lift(lambda a: a % (256 if get else 2**32), m.regs["zrax"])
    raise ValueError("no RET within bound")


def paths(m, image, kind, domain):
    try:
        yield domain, run(m, image, kind, domain)
    except Split as split:
        mask, = split.args
        for value in (False, True):
            sub = [i for i, b in zip(domain, mask, strict=True) if b == value]
            require(0 < len(sub) < len(domain), "invalid split")
            yield from paths(m, image, kind, sub)


DOMAINS = dict(put1=range(128), put2=range(128, 16384), get1=range(128), get2=range(16384))
NS = "Silmaril.Machine.Ghidra.Varint.CodecOracle"


def collect(m, image, kind, domain):
    schema = None
    seen = set()
    for sub, (rows, ret) in paths(m, image, kind, list(domain)):
        meta = [(pc, fetch, window, nxt, sp, halt, [(k, a) for k, a, _ in ops])
                for pc, fetch, window, nxt, sp, halt, ops in rows]
        if schema is None:
            schema = meta, ret
            data = [[None] * len(domain) for *_, ops in rows for _ in ops]
        require((meta, ret) == schema and type(ret) is int, "nonuniform path or return")
        require(not seen.intersection(sub), "duplicate lane")
        seen.update(sub)
        values = (v for *_, ops in rows for _, _, v in ops)
        for col, v in zip(data, values, strict=True):
            for i, byte in zip(sub, columns(v, len(sub)), strict=True):
                require(type(byte) is int and 0 <= byte < 256, "non-byte")
                col[i - domain.start] = byte
    require(seen == set(domain), "incomplete path")
    return *schema, data


def compress(domain, col):
    if min(col) == max(col):
        return f".lit {col[0]}"
    for shift in range(14):
        for width in range(1, 9):
            div, mod = 2**shift, 2**width
            add = col[0] - domain.start // div % mod
            if add >= 0 and all(i // div % mod + add == v for i, v in zip(domain, col, strict=True)):
                return f".field {div} {mod} {add}"
    raise ValueError("unrepresentable column")


def render(rows, ret, fields):
    fields = iter(fields)
    parts = []
    for pc, fetch, window, nxt, sp, halt, ops in rows:
        kinds = {":R": ".read", ":W": ".write"}
        accesses = ", ".join(f"⟨{kinds[k]}, {a}, {next(fields)}⟩" for k, a in ops)
        start = f"  ⟨{pc}, {fetch}, {window}, {nxt}, {sp}, {str(halt).lower()},"
        parts.append(start + ("\n    " if len(accesses) > 30 else " ") + f"[{accesses}]⟩")
    return "⟨[\n" + ",\n".join(parts) + f"], {ret}⟩"


def source(m, image, out):
    header = f"module\n\npublic import {NS}.Table\n\n@[expose] public section\n\nnamespace {NS}\n"
    chunks = [", ".join(map(str, image[i:i+20])) for i in range(0, len(image), 20)]
    text = [header, "-- Derived from the independent Sail x86 dispatcher. See codec-oracle/derive.py.",
            "def snapshotBytes : List Nat := [\n  " + ",\n  ".join(chunks) + "]"]
    for kind, domain in DOMAINS.items():
        rows, ret, data = collect(m, image, kind, domain)
        # Preserve uncompressed columns independently of the expression search.
        (out / f"{kind}.json").write_text(json.dumps([rows, ret, data]))
        fields = [compress(domain, col) for col in data]
        text.append(f"def {kind} : Path := " + render(rows, ret, fields))
        print(f"{kind}: {len(domain)} lanes, {len(rows)} retirements, {len(fields)} bytes", flush=True)
    text.append(f"end {NS}\n")
    (out / "Snapshot.lean").write_text("\n\n".join(text))


if __name__ == "__main__":
    model = Model(Path(sys.argv[1]))
    image = bytes.fromhex((Path(__file__).parents[1] / "codec/codec.hex").read_text())
    require(hashlib.sha256(image).hexdigest() ==
            "160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81", "codec bytes")
    source(model, image, Path(sys.argv[2]))
