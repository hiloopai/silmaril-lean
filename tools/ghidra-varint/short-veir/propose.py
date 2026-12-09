"""Propose block frames and Lean proof terms. No proposal is trusted."""

import json
import operator
import re
import sys
from pathlib import Path

PATHS = {
    "Put1": [0, 1, 2, 76, 77, 95, 96, 97, 98, 99],
    "Put2": [0, 1, 2, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93],
    "Get1": [0, 1, 102, 103, 104, 105, 106, 107, 108, 109, 193, 194, 195, 196, 197],
    "Get2": [0, 1, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
             115, 116, 199, 200, 201, 202, 203, 204, 205, 206, 207],
}


def parse(text, ids):
    """Pair textual SSA names with IDs read back from the verified context."""
    blocks = []
    for line in text.splitlines()[1:-1]:
        if line.startswith("  ^"):
            label, args = re.match(r"  \^(\w+)\((.*)\):", line).groups()
            ptr, *ops = ids[len(blocks)]
            blocks.append((label, ptr, re.findall(r"%\w+", args), []))
        elif '"' in line:
            out, code, args, tail = re.fullmatch(
                r'    (?:(%\w+) = )?"([.\w]+)"\(([^)]*)\)(.*)', line
            ).groups()
            rows = blocks[-1][3]
            rows.append((ops[len(rows)], out, code, re.findall(r"%\w+", args), tail))
    return blocks


def bit(v):
    w, value = v
    return f"{value}#{w}" if isinstance(value, int) else value


def rv(v):
    w, value = v
    if not w:
        return f"addr {value}"
    return f"bv {bit(v)}"


def scalar(op, vs, tail):
    """Propose closed constants or symbolic BitVec terms for pure operations."""
    if op == "llvm.inttoptr":
        return 0, vs[0][1]
    w = int(tail.split(" -> i")[-1])
    if op == "arith.constant":
        return w, int(re.search(r"value = (\d+)", tail)[1])
    f = op.split(".")[-1]
    width, x = vs[0]
    a = bit(vs[0])
    if f == "select":
        assert x in (0, 1)
        return vs[1] if x else vs[2]
    if f in ("extsi", "extui", "trunci", "ctpop"):
        if isinstance(x, int):
            if f == "ctpop":
                x = x.bit_count()
            elif f == "extsi" and x >= 2**(width - 1):
                x -= 2**width
            return w, x % 2**w
        func = {"extsi": f"signExtend {w}", "ctpop": "cpop"}.get(f, f"setWidth {w}")
        return w, f"(BitVec.{func} {a})"
    y = vs[1][1]
    b = bit(vs[1])
    closed = isinstance(x, int) and isinstance(y, int)
    if f == "cmpi":
        pred = int(re.search(r"predicate = (\d+)", tail)[1])
        if closed:
            sign = 2**(width - 1)
            return w, int({0: x == y, 1: x != y, 2: (x ^ sign) < (y ^ sign),
                           6: x < y, 7: x <= y}[pred])
        expr = {0: f"{a} == {b}", 1: f"{a} != {b}", 2: f"BitVec.slt {a} {b}",
                6: f"BitVec.ult {a} {b}"}[pred]
        return w, f"(BitVec.ofBool ({expr}))"
    if closed:
        fn = {"addi": operator.add, "subi": operator.sub, "andi": operator.and_,
              "ori": operator.or_, "xori": operator.xor, "shli": operator.lshift,
              "shrui": operator.rshift, "muli": operator.mul}[f]
        return w, fn(x, y) % 2**w
    symbol = {"addi": "+", "subi": "-", "andi": "&&&", "ori": "|||", "xori": "^^^",
              "shli": "<<<", "shrui": ">>>", "muli": "*"}[f]
    return w, f"({a} {symbol} {b})"


def listing(items):
    return "[" + ", ".join(items) + "]"


def generate(blocks, name):
    path = PATHS[name]
    put = name.startswith("Put")
    width = int(name[-1])
    params = "(x : Nat)" if put else ("(a : UInt8)" if width == 1 else "(a b : UInt8)")
    names = "x" if put else ("a" if width == 1 else "a b")
    args = [(64, t) for t in ([192, "(BitVec.ofNat 64 x)"] if put else [272, 0]) +
            [16, 32, 72, 0, 80, 65536, 65632]]
    env, ptrs = {}, {}
    frames, proofs = [], []
    for j, i in enumerate(path):
        _, ptr, argnames, rows = blocks[i]
        # A live external operand must be supplied by the preceding frame.
        used = {v for t in path[j:] for _, _, _, vs, _ in blocks[t][3] for v in vs}
        carry = listing(f"({ptrs[k]}, {rv(v)})" for k, v in env.items() if k in used)
        frame = f"⟨{i}, ⟨{ptr}⟩, #{listing(map(rv, args))}, {carry}⟩"
        declared = params
        for var in names.split():
            if not re.search(rf"\b{var}\b", frame):
                declared = re.sub(rf"\b{var}\b", f"_{var}", declared)
        frames.append(f"def f{i} {declared} : Frame := {frame}")
        for k, (vname, v) in enumerate(zip(argnames, args, strict=True)):
            ptrs[vname] = f".blockArgument ⟨⟨{ptr}⟩, {k}⟩"
            env[vname] = v
        binders, steps = [], []
        saved = None
        m = "m"
        for oid, out, op, operands, tail in rows:
            vs = [env[v] for v in operands]
            if out:
                ptrs[out] = f".opResult ⟨⟨{oid}⟩, 0⟩"
            if op == "llvm.load":
                p = vs[0][1]
                v = {65552: "a", 65553: "b", 65648: "255", 65649: "255"}[p]
                env[out] = (8, 255 if v == "255" else f"(BitVec.ofNat 8 {v}.toNat)")
                binders.extend(["(obj : m.objects = objects)", f"(mem : m.byte {p} = ⟨{v},0⟩)"])
                steps += [f"refine ⟨#[{rv(env[out])}], m, ?_, ?_⟩",
                          f"· exact ld m {p} {v} (by decide) obj (by simp [objects, MemoryObject.holds]) mem"]
            elif op == "llvm.store":
                p = vs[1][1]
                w = vs[0][0]
                n = w // 8
                if p < 65632:
                    # Plans.lean must prove the proposed arithmetic value equals
                    # the SSA store operand. The next store sets the shadow.
                    v = {
                        "Put1": "x",
                        "Put2": "(x % 128)" if p == 65553 else "(128 + x / 128)",
                        "Get1": "a.toNat",
                        "Get2": "((a.toNat - 128) * 128 + b.toNat)",
                    }[name]
                    saved = f"(save m {p - 65536} {n} {v})"
                    binders += ["(obj : m.objects = objects)", f"(val : {rv(vs[0])} = word {w} {v})"]
                    if w == 64:
                        binders += [f"(bound : {v} < 2^64)"]
                else:
                    v = str(2**w - 1)
                updated = f"(paint {m} {p} {n} {v})"
                more = "" if w == 8 else (" bound" if p < 65632 else " (by decide)")
                steps += [f"refine ⟨#[], {updated}, ?_, ?_⟩",
                          f"· change interpretOp' (.llvm .store) storeProps #[] "
                          f"#[{rv(vs[0])}, addr {p}] #[] {m} = _"]
                if p < 65632:
                    steps.append("  rw [val]")
                steps.append(f"  exact st{n} {m} {p} {v} (by decide) obj (by simp [objects, MemoryObject.holds]){more}")
                m = updated
            elif op == "cf.cond_br":
                targets = re.findall(r"\^(\w+)", tail)
                pick = targets.index(blocks[path[j + 1]][0])
                size = int(re.search(r"i32: 1, (\d+)", tail)[1])
                args = vs[1+size:] if pick else vs[1:1+size]
                cond = 1 - pick
                if isinstance(vs[0][1], int):
                    assert vs[0][1] == cond
                    steps.append(f"refine ⟨{cond}, rfl, ?_⟩")
                else:
                    binders.append(f"(test : {rv(vs[0])} = word 1 {cond})")
                    steps += [f"refine ⟨{cond}, ?_, ?_⟩", "· exact congrArg some test"]
            elif op == "cf.br":
                args = vs
            elif op != "func.return":
                env[out] = scalar(op, vs, tail)
        if j == len(path) - 1:
            claim = f"Stop (f{i} {names}) m {width}"
            if put:
                steps.append("exact ⟨rfl, rfl, rfl, rfl, rfl⟩")
            else:
                binders.append(f"(count : {rv(vs[1])} = word 64 {width})")
                steps.append("exact ⟨rfl, rfl, rfl, congrArg some count, rfl⟩")
        else:
            if saved is not None:
                m = saved
            claim = f"Edge (f{i} {names}) (f{path[j + 1]} {names}) m {m}"
            steps.append("exact ⟨rfl, rfl, rfl⟩")
        proofs.append(f"theorem s{i} {params} (m : MemoryState) {' '.join(binders)} :\n"
                      f"    {claim} := by\n  " + "\n  ".join(steps))
    imports = Path("ShortVeir/Calls.lean").read_text().split("@[expose]")[0]
    print(imports, f"""public import ShortVeir.Calls

@[expose] public section
namespace ShortVeir.{name}
open Veir
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000""", *frames, *proofs, f"end ShortVeir.{name}", sep="\n\n")


if __name__ == "__main__":
    indices = [json.loads(row) for row in Path(sys.argv[1]).read_text().splitlines()]
    generate(parse(Path("program.mlir").read_text(), indices), sys.argv[2])
