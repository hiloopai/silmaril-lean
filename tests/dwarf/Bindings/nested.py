"""Nested DWARF 4/5 inline traces. See docs/ssa/dwarf/bindings.md for the fixture ABI."""

from pathlib import Path
import hashlib
import subprocess
import tempfile

from elftools.elf.elffile import ELFFile

root = Path(__file__).resolve().parent


# Offsets in the single debug_info contribution, with no search by name or origin.
# Each row pins (caller, mid, leaf, source block, local, unused), followed by
# two concrete (mid, leaf, lexical block, local) instances in execution order.
pins = {
    ("gcc", 4): (
        (39, 337, 365, 390, 391, 403),
        (121, 154, 187, 208),
        (225, 258, 291, 312),
    ),
    ("gcc", 5): (
        (42, 333, 361, 386, 387, 397),
        (120, 153, 185, 206),
        (223, 255, 287, 308),
    ),
    ("clang", 4): (
        (121, 97, 42, 65, 66, 77),
        (191, 218, 245, 258),
        (268, 295, 322, 335),
    ),
    ("clang", 5): (
        (95, 78, 39, 55, 56, 64),
        (137, 157, 177, 183),
        (193, 213, 233, 239),
    ),
}


def run(*args, **kw):
    return subprocess.check_output(args, text=True, **kw)


def array(elf, name):
    data = elf.get_section_by_name(".debug_" + name).data()
    return (
        "#["
        + ",\n      ".join(
            ", ".join(map(str, data[i : i + 16])) for i in range(0, len(data), 16)
        )
        + "]"
    )


def test(cc, binary, v, tmp):
    obj, exe = tmp / "test.o", tmp / "probe"
    run(
        binary,
        "-O2",
        "-gdwarf-" + str(v),
        "-gstrict-dwarf",
        "-fdebug-prefix-map=" + str(root) + "=.",
        "-c",
        "nested.c",
        "-o",
        obj,
        cwd=root,
    )
    run(binary, "-O2", "-no-pie", obj, "main.c", "-o", exe, cwd=root)
    run(exe)
    gcc = cc == "gcc"
    with exe.open("rb") as f:
        elf = ELFFile(f)
        (sym,) = elf.get_section_by_name(".symtab").get_symbol_by_name("caller")
        start, size = sym["st_value"], sym["st_size"]
        code = elf.get_section(sym["st_shndx"])
        j = start - code["sh_addr"]
        observed = code.data()[j : j + size].hex()
        # Two NOPs. GCC then computes 3*b+1, 3*a+1 and their sum.
        # Clang adds a+b before scaling. Reject a changed instruction shape.
        expected = (
            "9090488d447601488d547f014801d0c3"
            if gcc
            else "90904801fe488d04764883c002c3"
        )
        assert observed == expected, observed
        cases = ""
        for wire, sec in [
            ("info", "info"),
            ("abbrev", "abbrev"),
            ("addr", "addr"),
            ("loc", "loc"),
            ("loclists", "loclists"),
            ("ranges", "ranges"),
            ("rnglists", "rnglists"),
            ("str", "str"),
            ("strOffsets", "str_offsets"),
            ("line", "line"),
            ("lineStr", "line_str"),
        ]:
            if elf.get_section_by_name(".debug_" + sec) is not None:
                cases += f"  | .{wire} => some ⟨{array(elf,sec)}⟩\n"
    command = 'printf "PC %lu %lu %lu\\n", $pc,$rdi,$rsi'
    trace = run(
        "gdb",
        "-nx",
        "-batch",
        "-ex",
        "set disable-randomization off",
        "-ex",
        f"break *{start}",
        "-ex",
        "run",
        "-ex",
        command,
        "-ex",
        "si",
        "-ex",
        command,
        exe,
        cwd=root,
    )
    snaps = [
        tuple(map(int, s.split()[1:]))
        for s in trace.splitlines()
        if s.startswith("PC ")
    ]
    assert snaps == [(start, 7, 11), (start + 1, 7, 11)]
    name = cc.capitalize() + str(v) + "Nested"
    profile = "gnuFlags" if (cc, v) == ("clang", 4) else "standard"
    policy = "dwarf5Primary" if (cc, v) == ("clang", 5) else "section214"

    def evidence(d, parent, source, bounds, external=False):
        par = "some (die " + str(parent) + ")" if parent else "none"
        intervals = ", ".join(f"⟨{start+l},{start+h}⟩" for l, h in bounds)
        return f"  | {d} => .ok ⟨cu,{par},cu,die {source},[{intervals}],{str(external).lower()}⟩\n"

    (fn, mid, leaf, scope, local, unused), *instances = pins[cc, v]
    mapping = evidence(fn, None, fn, [(0, size)])
    samples = ""
    for n, (d, inner, block, binding) in enumerate(instances):
        base = [(n, n + 1)]
        outer = ([(0, 1), (7, 12)] if n == 0 else [(1, 7)]) if gcc else base
        mapping += (
            evidence(d, fn, mid, outer)
            + evidence(inner, d, leaf, base)
            + evidence(block, inner, scope, base, not gcc)
        )
        pc, rdi, rsi = snaps[n]
        reg, value = (5, 7) if n == 0 else (4, 11)
        samples += f"""private def sample{n} : Trace.Sample where
  pc := {pc}
  machine := {{
    size := .double, pc := {pc}, mem := fun _ => none
    reg := fun i => if i = 5 then some {rdi} else if i = 4 then some {rsi} else none }}
  frameBase := none
  file := file
  line := 5
  callers := [⟨.call (die {inner}), file, 10, none⟩,⟨.call (die {d}), file, {13+n}, none⟩]
  value := .ok ⟨[⟨die {inner},die {leaf}⟩,⟨die {d},die {mid}⟩,⟨die {fn},die {fn}⟩],
    ⟨die {binding},die {local}⟩,.variable,⟨64,{value},some [⟨.register {reg},64,0⟩]⟩⟩
"""
    text = f"""module
import Silmaril.Dwarf.Bindings.Trace.Thms
meta import Silmaril.Dwarf.Bindings.Trace.Defs
open Silmaril.Dwarf Silmaril.Dwarf.Bindings
namespace {name}
deriving instance DecidableEq for Except
private def sections : Info.Sections
{cases}  | _ => none
private def die (n : Nat) : DieId := ⟨0,n⟩
private def cu : Info.UnitId := ⟨0,.info,0⟩
private def file : Line.FileKey := ⟨[46],[],{list(b"nested.c")}⟩
private def refs : Inline.Evidence := fun id => match id.offset with
{mapping}  | _ => .error .unavailable
private def input : Result Trace.Input := do
  let units ← (Info.decode .{profile} .little sections 0 .info).mapError Projection.problem
  unless units.length = 1 do throw .conflict
  let cat : Info.Catalog := {{ units }}
  let dead ← Projection.target cat (die {unused})
  unless dead.die.tag = 0x34 ∧ dead.die.parent = some {scope} do throw .conflict
  let pin ← Projection.target cat (die {fn})
  return ⟨cat,.{profile},pin,refs,.ofSections cat (fun _ => sections),cu,0,
    {{ endian := .little, v4AddressSize := 8, v4CompDir := [46], sections }},.{policy}⟩
{samples}
private def check (key : Key) (second : Trace.Sample) : Except Trace.Error Unit := do
  Trace.validate (← input.mapError Trace.Error.setup) key [sample0,second]
private def selected : Key := .source (die {local})
#guard check selected sample1 = .ok ()
#guard check selected {{sample1 with value := sample0.value}} = .error (.sample 1 {start+1} (.binding .mismatch))
#guard check selected {{sample1 with callers := sample0.callers}} = .error (.sample 1 {start+1} (.binding .mismatch))
#guard check (.name "local") sample1 = .error (.sample 0 {start} (.binding .ambiguous))
private def lost (pc : Nat) : Result Unit := do
  let i ← input
  let rows := Inline.collect i.cat i.profile i.sections.tables i.pin i.scopes
  let b ← lookup rows pc (.source (die {unused}))
  let _ ← concreteStorage i.cat i.sections.storage b.entity.die
  return ()
#guard lost {start} = .error .{'unavailable' if gcc else 'absent'}
#guard lost {start+1} = .error .{'unavailable' if gcc else 'absent'}
end {name}
"""
    path = tmp / (name + ".lean")
    path.write_text(text)
    subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", path], check=True
    )
    print(
        name,
        profile,
        hashlib.sha256(exe.read_bytes()).hexdigest(),
        hex(start),
        hex(start + 1),
        "unavailable" if gcc else "absent",
        "passed",
        flush=True,
    )


if not __debug__:
    raise RuntimeError("Machine code and register checks require Python assertions")
with tempfile.TemporaryDirectory() as tmp:
    # Lake can put a different, unversioned clang first on PATH.
    for cc, binary in (("gcc", "gcc-14"), ("clang", "clang-19")):
        print(run(binary, "--version").splitlines()[0])
        for v in (4, 5):
            test(cc, binary, v, Path(tmp))
