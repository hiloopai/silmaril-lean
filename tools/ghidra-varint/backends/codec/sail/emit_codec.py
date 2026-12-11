"""Emit the codec graph and its independent invocation/trace driver in Sail."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1] / "sail")]
from codec_program import load
from emit import expression, literal


def scalar(op, width, a, b=None):
    match op:
        case "INT_SEXT":
            return f"sail_sign_extend({a}, {width})"
        case "INT_LEFT":
            return (f"if unsigned({b}) < {width} then sail_shiftleft({a}, unsigned({b})) "
                    f"else {literal(0, width // 8)}")
        case "INT_XOR":
            return f"xor_vec({a}, {b})"
        case "BOOL_NEGATE":
            return f"if {a} == 0x00 then 0x01 else 0x00"
        case "BOOL_OR":
            return f"if {a} == 0x00 & {b} == 0x00 then 0x00 else 0x01"
        case "INT_LESS":
            return f"if unsigned({a}) < unsigned({b}) then 0x01 else 0x00"
        case "INT_SBORROW":
            return f"if signed(sub_bits({a}, {b})) != signed({a}) - signed({b}) then 0x01 else 0x00"
        case _:
            return expression(op, width, a, b)


def packet(block, widths):
    temps = {}

    def read(node):
        kind, key, size = node
        if kind == "imm":
            return literal(key, size)
        if kind == "tmp":
            return temps[key]
        name = f"s.r_{key}"
        return name if size == widths[key] else f"truncate({name}, {8 * size})"

    layout = "l" if any(op.endswith("_RAM") for op, *_ in block["body"]) else "_l"
    yield f'function block_{block["pc"]}({layout} : layout, incoming : regs, m : memory) -> flow = {{'
    mutable = any(op != "STORE_RAM" and dst[0] == "reg" for op, dst, *_ in block["body"])
    yield "  var s = incoming;" if mutable else "  let s = incoming;"
    mem = "m"
    indent = "  "
    for i, (op, dst, *args) in enumerate(block["body"]):
        kind, key, size = dst
        if op in ("LOAD_RAM", "STORE_RAM"):
            if op == "LOAD_RAM":
                call = f"read_byte(l, {mem}, unsigned({read(args[0])}))"
            else:
                src, = args
                val = read(src) if src[2] == 8 else f"sail_zero_extend({read(src)}, 64)"
                call = f"write_bytes(l, {mem}, unsigned({read(dst)}), {src[2]}, {val})"
            mem = f"m{i}"
            rhs = f"v{i}" if op == "LOAD_RAM" else "_"
            yield f"{indent}match {call} {{"
            yield f"{indent}  Failure(e) => Failed(e),"
            yield f"{indent}  Success({rhs}, {mem}) => {{"
            indent += "    "
            if op == "STORE_RAM":
                continue
        else:
            rhs = scalar(op, 8 * size, *map(read, args))
        if kind == "tmp":
            temps[key] = f"t{i}"
            yield f"{indent}let t{i} : bits({8 * size}) = {rhs};"
        else:
            if size < widths[key]:
                rhs = f"s.r_{key}[{8 * widths[key] - 1} .. {8 * size}] @ ({rhs})"
            yield f"{indent}s.r_{key} = {rhs};"
    match block["exit"]:
        case ["return"]:
            yield f"{indent}Done(s, {mem})"
        case ["jump", pc]:
            yield f"{indent}Next({pc}, s, {mem})"
        case ["branch", cond, taken, fall]:
            yield f"{indent}Next((if {read(cond)} == 0x00 then {fall} else {taken}), s, {mem})"
        case control:
            raise ValueError(f"unsupported terminator {control}")
    while len(indent) > 2:
        indent = indent[:-4]
        yield indent + "  }"
        yield indent + "}"
    yield "}\n"


def model(graph):
    yield "default Order dec\n$include <prelude.sail>\n"
    widths = dict(graph["regs"])
    fields = [f"r_{k} : bits({8 * n})" for k, n in widths.items()]
    yield "struct regs = { " + ", ".join(fields) + " }"
    yield (HERE / "memory.sail").read_text()
    yield "function initial(entry : int, l : layout, x : bits(64)) -> regs = struct {"
    args = {
        "rdi": "get_slice_int(64, l.buffer, 0)",
        "rsi": "if entry == 272 then get_slice_int(64, l.result, 0) else x",
        "rsp": "get_slice_int(64, l.rsp, 0)",
    }
    yield ",\n".join(f"  r_{k} = {args.get(k, literal(0, n))}" for k, n in widths.items())
    yield "}\n"
    yield """val popcount : forall 'n, 'n > 0. bits('n) -> bits(8)
function popcount(x) = {
  var count : bits(8) = 0x00;
  foreach (i from 0 to 'n - 1)
    if x[i] == bitone then count = add_bits(count, 0x01);
  count
}
"""
    for b in graph["blocks"]:
        yield from packet(b, widths)
    yield "function step(pc : int, l : layout, s : regs, m : memory) -> flow = match pc {"
    for b in graph["blocks"]:
        pc = b["pc"]
        yield f"  {pc} => block_{pc}(l, s, m),"
    yield "  _ => Failed(BadPC())\n}\n"


def caller(case):
    cells = case["bytes"]
    ready = sum(1 << i for i, b in enumerate(cells) if b < 256)
    data = sum(b << (i * 8) for i, b in enumerate(cells) if b < 256)
    events = ", ".join(
        f"struct {{ kind = {kind.title()}, tag = {tag.title()}, addr = {a}, width = {n}, value = {v} }}"
        for kind, tag, a, n, v in reversed(case["events"])
    )
    return (f'struct {{ base = {case["base"]}, len = {len(cells)}, ready = {ready}, '
            f'data = {data}, count = {len(case["events"])}, events = [|{events}|] }}')


def driver(graph):
    yield "function show_row(first : bool, pc : int, s : regs, count : int) -> unit = {"
    yield '  if first == false then print(","); print("["); print(dec_str(pc));'
    for name, _ in graph["regs"]:
        yield f'  print(","); print(dec_str(unsigned(s.r_{name})));'
    yield '  print(","); print(dec_str(count)); print("]")\n}\n'
    yield (HERE / "observe.sail").read_text()
    yield "function main() -> unit = {"
    for case in graph["cases"]:
        buf, res, rsp = case["layout"]
        layout = f"struct {{ buffer = {buf}, result = {res}, rsp = {rsp} }}"
        yield f'  run({layout}, {caller(case)}, {case["pc"]}, {literal(case["x"], 8)}, {case["fuel"]});'
    yield "}\n"


if __name__ == "__main__":
    data = load(sys.argv[1])
    dest = Path(sys.argv[2])
    (dest / "model.sail").write_text("\n".join(model(data)), encoding="utf-8")
    (dest / "driver.sail").write_text("\n".join(driver(data)), encoding="utf-8")
