"""Import raw listings from the repository's pinned x86-64 SLEIGH language."""
from hashlib import sha256
from pathlib import Path
import sys

import pypcode

# Share the fixture generator's exact register slices, vocabulary and pins.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from codec import regenerate as profile
sys.path.pop(0)

LIMIT = 1 << 64


def node(v):
    space, n, i = v.space.name, v.size, v.offset
    if n in (1, 4, 8) and 0 <= i < LIMIT:
        if space == "const" and i < 1 << (8*n):
            return {"k": dict(bytes=n, value=i)}
        if space == "unique" and i % 8 == 0:
            return {"u": dict(offset=i, bytes=n)}
        if space == "register":
            name = v.getRegisterName()
            if profile.REGISTERS.get(name) == (i, n):
                return name
    alias = v.getRegisterName() if space == "register" else ""
    raise ValueError(f"unsupported varnode {space}[{i:#x}:{n}] {alias}")


def operation(op):
    name, dst, args = op.opcode.name, op.output, op.inputs
    if dst is not None:
        if dst.space.name not in ("register", "unique"):
            raise ValueError(f"unsupported destination space {dst.space.name}")
        d = node(dst)
        if name == "INT_NEGATE":
            if len(args) != 1 or args[0].size != dst.size:
                raise ValueError("expected one input matching the destination width")
            # SLEIGH ones complement. Keep subsequent slice/flag operations intact.
            mask = {"k": dict(bytes=dst.size, value=(1 << (8 * dst.size)) - 1)}
            return {"binary": dict(op="INT_XOR", dst=d, a=node(args[0]), b=mask)}
        if name in profile.UNARY and len(args) == 1:
            return {"unary": dict(op=name, dst=d, a=node(args[0]))}
        if name in profile.BINARY and len(args) == 2:
            return {"binary": dict(op=name, dst=d, a=node(args[0]), b=node(args[1]))}
        if name == "LOAD" and len(args) == 2:
            profile.ram(*args)
            return {"LOAD_RAM": dict(dst=d, addr=node(args[1]))}
    elif name == "STORE" and len(args) == 3:
        profile.ram(*args[:2])
        return {"STORE_RAM": dict(addr=node(args[1]), value=node(args[2]))}
    elif name == "RETURN" and len(args) == 1 and args[0].size == 8:
        return {"RETURN": dict(target=node(args[0]))}
    elif name in ("BRANCH", "CBRANCH") and len(args) == (1 if name == "BRANCH" else 2):
        t = args[0]
        if t.space.name == "const":
            raise ValueError("relative intra-instruction p-code branch is unrepresentable")
        if t.space.name != "ram" or t.size != 8 or not 0 <= t.offset < LIMIT:
            raise ValueError("expected an absolute 64-bit RAM branch target")
        fields = dict(target=t.offset)
        if name == "CBRANCH":
            if args[1].size != 1:
                raise ValueError("expected a byte branch condition")
            fields["cond"] = node(args[1])
        return {name: fields}
    raise ValueError("unsupported opcode or operand shape")


def listing(translation, base, length):
    """Import a live pypcode Translation from the pinned context over one span."""
    end = base + length
    if not 0 <= base < end < LIMIT:
        raise ValueError("empty or wrapping code span")
    program = []
    pc = base
    for index, op in enumerate(translation.ops):
        name = op.opcode.name
        here = pc if name == "IMARK" or not program else program[-1]["pc"]
        try:
            if name == "IMARK":
                if op.output is not None or len(op.inputs) != 1:
                    raise ValueError("expected one instruction span")
                v = op.inputs[0]
                if (v.space.name != "ram" or v.offset != pc or
                        not 1 <= v.size <= min(15, end-pc)):
                    raise ValueError("gapped, overlapping or truncated instruction span")
                program.append(dict(pc=pc, size=v.size, ops=[]))
                pc += v.size
            elif program:
                program[-1]["ops"].append(operation(op))
            else:
                raise ValueError("missing initial IMARK")
        except ValueError as exc:
            raise ValueError(f"PC {here:#x}, op {index} {name}: {exc}") from exc
    if pc != end:
        raise ValueError(f"incomplete SLEIGH listing at {pc:#x}, expected end {end:#x}")
    return program


def lift(data, base):
    if not 0 <= base < base + len(data) < LIMIT:
        raise ValueError("empty or wrapping code span")
    if pypcode.__version__ != "3.3.3":
        raise ValueError("pypcode==3.3.3 required")
    lang = pypcode.ArchLanguage.from_id("x86:LE:64:default")
    for path, digest in [(lang.slafile_path, profile.SLA_SHA256),
                         (lang.pspec_path, profile.PSPEC_SHA256)]:
        if sha256(Path(path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected SLEIGH artifact {Path(path).name}")
    ctx = pypcode.Context(lang)
    try:
        translation = ctx.translate(data, base_address=base)
    except (pypcode.BadDataError, pypcode.DecoderError,
            pypcode.LowlevelError, pypcode.UnimplError) as exc:
        raise ValueError(f"SLEIGH decode failure in span at {base:#x}: {exc}") from exc
    return listing(translation, base, len(data))
