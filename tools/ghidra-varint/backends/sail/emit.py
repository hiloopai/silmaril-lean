"""Emit Sail step functions and a separate trace driver for a checked graph."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from program import load


def literal(value, size):
    return f"0x{value:0{size * 2}x}"


def expression(op, width, a, b=None):
    if op == "COPY":
        return a
    if op == "INT_ZEXT":
        return f"sail_zero_extend({a}, {width})"
    if op == "BOOL_NEGATE":
        return f"xor_vec({a}, 0x01)"
    if op == "POPCOUNT":
        return f"popcount({a})"
    if op == "INT_MULT":
        return f"get_slice_int({width}, unsigned({a}) * unsigned({b}), 0)"
    if op == "INT_RIGHT":
        return (f"if unsigned({b}) < {width} then sail_shiftright({a}, unsigned({b})) "
                f"else {literal(0, width // 8)}")
    functions = {"INT_ADD": "add_bits", "INT_SUB": "sub_bits",
                 "INT_AND": "and_vec", "INT_OR": "or_vec"}
    if op in functions:
        return f"{functions[op]}({a}, {b})"
    tests = {
        "INT_EQUAL": f"{a} == {b}",
        "INT_NOTEQUAL": f"{a} != {b}",
        "INT_SLESS": f"signed({a}) < signed({b})",
        "INT_CARRY": f"unsigned(add_bits({a}, {b})) < unsigned({a})",
        "INT_SCARRY": f"signed(add_bits({a}, {b})) != signed({a}) + signed({b})",
    }
    return f"if {tests[op]} then 0x01 else 0x00"


def block_code(block, widths):
    temps = {}

    def read(node):
        kind, key, size = node
        if kind == "imm":
            return literal(key, size)
        if kind == "tmp":
            return temps[key]
        if kind == "reg":
            name = f"s.r_{key}"
            return name if size == widths[key] else f"truncate({name}, {8 * size})"
        raise ValueError(f"unsupported operand {node}")

    yield f'function block_{block["pc"]}(incoming : regs) -> flow = {{'
    mutable = any(dst[0] == "reg" for _, dst, *_ in block["body"])
    yield "  var s = incoming;" if mutable else "  let s = incoming;"
    for i, (op, dst, *args) in enumerate(block["body"]):
        kind, key, size = dst
        rhs = expression(op, 8 * size, *map(read, args))
        if kind == "tmp":
            temps[key] = f"t{i}"
            yield f"  let t{i} : bits({8 * size}) = {rhs};"
        elif kind == "reg":
            if size < widths[key]:
                rhs = f"s.r_{key}[{8 * widths[key] - 1} .. {8 * size}] @ ({rhs})"
            yield f"  s.r_{key} = {rhs};"
        else:
            raise ValueError(f"unsupported destination {dst}")
    match block["exit"]:
        case ["return"]:
            yield "  Done(s)"
        case ["jump", pc]:
            yield f"  Next({pc}, s)"
        case ["branch", cond, taken, fall]:
            yield f"  if {read(cond)} == 0x00 then Next({fall}, s) else Next({taken}, s)"
        case control:
            raise ValueError(f"unsupported terminator {control}")
    yield "}\n"


def model(program):
    yield "default Order dec\n$include <prelude.sail>\n"
    regs = dict(program["regs"])
    yield "struct regs = {"
    yield ",\n".join(f"  r_{name} : bits({8 * size})" for name, size in regs.items())
    yield "}\n"
    yield "union flow = { Next : (int, regs), Done : regs, BadPC : unit }\n"
    yield """val popcount : forall 'n, 'n > 0. bits('n) -> bits(8)
function popcount(x) = {
  var count : bits(8) = 0x00;
  foreach (i from 0 to 'n - 1)
    if x[i] == bitone then count = add_bits(count, 0x01);
  count
}
"""
    for block in program["blocks"]:
        yield from block_code(block, regs)
    yield "function step(pc : int, s : regs) -> flow = match pc {"
    for block in program["blocks"]:
        pc = block["pc"]
        yield f"  {pc} => block_{pc}(s),"
    yield "  _ => BadPC()\n}\n"


def driver(program):
    yield r"""function run(initial : regs, entry : int, budget : int) -> unit = {
  var s = initial;
  var pc : int = entry;
  var halted : bool = false;
  var fuel : int = budget;
  print("{\"trace\":[");
  while fuel > 0 & halted == false do {
    if fuel != budget then print(",");
    print("[");
    print(dec_str(pc));
    match step(pc, s) {
      Next(target, next) => { pc = target; s = next },
      Done(final) => { halted = true; s = final },
      BadPC() => assert(false, "unknown block")
    };"""
    for name, _ in program["regs"]:
        yield f'    print(","); print(dec_str(unsigned(s.r_{name})));'
    yield r"""    print("]");
    fuel = fuel - 1;
  };
  if halted then print_endline("],\"status\":\"ok\"}")
  else print_endline("],\"status\":\"exhausted\"}")
}
"""
    yield "function main() -> unit = {"
    for case in program["cases"]:
        values = ", ".join(
            f"r_{name} = {literal(value, size)}"
            for (name, size), value in zip(program["regs"], case["regs"], strict=True)
        )
        yield f'  run(struct {{ {values} }}, {case["pc"]}, {case["fuel"]});'
    yield "}\n"


if __name__ == "__main__":
    graph = load(sys.argv[1])
    dest = Path(sys.argv[2])
    (dest / "model.sail").write_text("\n".join(model(graph)), encoding="utf-8")
    (dest / "driver.sail").write_text("\n".join(driver(graph)), encoding="utf-8")
