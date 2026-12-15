"""Ingest live AMD64 IRSBs through the pinned repository extractor."""

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "vex-ghidra"))
import export_vex as upstream

# The extractor emits constructor literals. Read just that grammar as data.
# Never compile rendered text or load serialized Python objects.
FIELDS = {
    "const": "width value",
    "get": "offset width",
    "tmp": "id",
    "op": "name args",
    "load": "endian width addr",
    "ite": "cond ifTrue ifFalse",
    "ccall": "callee retWidth args",
    "mark": "address length delta",
    "wrTmp": "id value",
    "put": "offset value",
    "store": "endian addr value",
    "abiHint": "base len nia",
    "exit": "guard target jumpKind ipOffset",
}
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|0x[0-9a-f]+|[0-9]+|\.[A-Za-z]+|[^\s]')


def literal(text):
    tokens = iter(TOKEN.findall(text))

    def take():
        t = next(tokens, None)
        if t is None:
            raise ValueError("incomplete extractor literal")
        return t

    def parse(t):
        if t == "(":
            v = parse(take())
            if take() != ")":
                raise ValueError("expected )")
            return v
        if t == "[":
            xs = []
            t = take()
            if t == "]":
                return xs
            while True:
                xs.append(parse(t))
                sep = take()
                if sep == "]":
                    return xs
                if sep != ",":
                    raise ValueError("expected comma")
                t = take()
        if t in (".le", ".be"):
            return t[1:]
        if t.startswith(".") and t[1:] in FIELDS:
            name = t[1:]
            return {name: {k: parse(take()) for k in FIELDS[name].split()}}
        if t.startswith('"'):
            return json.loads(t)
        if t[0].isdigit():
            return int(t, 0)
        raise ValueError(f"unexpected extractor token {t!r}")

    value = parse(take())
    if next(tokens, None) is not None:
        raise ValueError("trailing extractor tokens")
    return value


def extract_blocks(irsbs):
    """Convert ordered live IRSBs to Raw.Block data independently of execution profile."""
    upstream.check_packages()
    blocks = []
    for b in irsbs:
        if (
            not isinstance(b, upstream.pyvex.IRSB)
            or b.arch != upstream.archinfo.ArchAMD64()
        ):
            raise ValueError("expected an AMD64 PyVEX IRSB")
        location = "type environment"
        try:
            types = [upstream.parse_width(t) for t in b.tyenv.types]
            statements = []
            if b.statements is None:
                raise ValueError("missing statements")
            for i, s in enumerate(b.statements):
                location = f"statement {i}"
                statements.append(literal(upstream.render_stmt(s)))
            location = "next"
            nxt = literal(upstream.render_expr(b.next))
            location = "IRSB"
            if not b.typecheck():
                raise ValueError("PyVEX typecheck failed")
            blocks.append(
                dict(
                    address=b.addr,
                    types=types,
                    statements=statements,
                    next=nxt,
                    jumpKind=b.jumpkind,
                    ipOffset=b.offsIP,
                )
            )
        except (ValueError, TypeError, AttributeError, IndexError) as exc:
            raise ValueError(f"block {b.addr:#x}, {location}: {exc}") from exc
    return blocks


def base_request(irsbs, context):
    if "blocks" in context:
        raise ValueError("context must omit blocks")
    blocks = extract_blocks(irsbs)
    for b in blocks:
        if b["jumpKind"] not in ("Ijk_Boring", "Ijk_Ret"):
            raise ValueError(
                f"block {b['address']:#x}: {b['jumpKind']} is outside base VEX (Calls is separate)"
            )
    return dict(context, blocks=blocks)


def calls_request(irsbs, context, resumes):
    """Require one explicit AMD64 fall-through address per call site."""
    if "blocks" in context or "expected" not in context:
        raise ValueError("Calls context needs expected and must omit blocks")
    irsbs = list(irsbs)
    blocks = []
    used = set()
    for b, raw in zip(irsbs, extract_blocks(irsbs), strict=True):
        resume = None
        if b.jumpkind == "Ijk_Call":
            resume = resumes.get(b.addr)
            if (
                type(resume) is not int
                or not 0 <= resume < 2**64
                or resume != b.addr + b.size
                or b.size <= 0
            ):
                raise ValueError(
                    f"call {b.addr:#x}: expected explicit resume {b.addr+b.size:#x}"
                )
            used.add(b.addr)
        elif b.jumpkind not in ("Ijk_Boring", "Ijk_Ret"):
            raise ValueError(f"block {b.addr:#x}: {b.jumpkind} outside Calls")
        blocks.append(dict(raw=raw, continuation=resume))
    if used != set(resumes):
        raise ValueError("resume supplied for unknown call site")
    return dict(context, blocks=blocks)


def lift(data, base, starts):
    upstream.check_packages()
    if not 0 <= base < base + len(data) <= 2**64:
        raise ValueError("invalid AMD64 image range")
    for addr in starts:
        if not base <= addr < base + len(data):
            raise ValueError(f"block {addr:#x} outside image")
        block = upstream.pyvex.IRSB(
            data[addr - base :],
            addr,
            upstream.archinfo.ArchAMD64(),
            opt_level=1,
            strict_block_end=True,
        )
        if not 0 < block.size <= base + len(data) - addr:
            raise ValueError(
                f"block {addr:#x}: empty or truncated lift ({block.jumpkind})"
            )
        yield block


def main():
    from run import translate, unique, invalid

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path, help="raw machine bytes")
    p.add_argument("context", type=Path, help="JSON request without blocks")
    p.add_argument("output", type=Path)
    p.add_argument("--base", type=lambda s: int(s, 0), default=0)
    p.add_argument(
        "--start",
        type=lambda s: int(s, 0),
        action="append",
        help="absolute IRSB start, repeatable; defaults to context.pc",
    )
    p.add_argument("--source", type=Path, help="save extracted request")
    p.add_argument(
        "--calls", action="store_true", help="use the Calls profile and guest.rip"
    )
    p.add_argument(
        "--resume",
        action="append",
        default=[],
        help="call block address=resume address, repeatable",
    )
    a = p.parse_args()
    context = json.loads(
        a.context.read_text(),
        object_pairs_hook=unique,
        parse_float=invalid,
        parse_constant=invalid,
    )
    if a.calls != ("expected" in context) or (a.resume and not a.calls):
        p.error("Calls context and resume metadata require --calls")
    entry = context["guest"]["rip"] if a.calls else context["pc"]
    blocks = lift(a.image.read_bytes(), a.base, a.start or [entry])
    if a.calls:
        resumes = unique(
            [tuple(int(n, 0) for n in pair.split("=")) for pair in a.resume]
        )
        request = calls_request(blocks, context, resumes)
    else:
        request = base_request(blocks, context)
    if a.source:
        a.source.write_text(json.dumps(request, indent=2) + "\n")
    out = translate(request)
    a.output.write_text(json.dumps(out, indent=2) + "\n")
    if "error" in out["result"]:
        raise SystemExit(
            ("Calls" if a.calls else "base VEX")
            + " execution fault: "
            + json.dumps(out["result"]["error"])
        )


if __name__ == "__main__":
    main()
