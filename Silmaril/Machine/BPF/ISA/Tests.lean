module

public import Silmaril.Machine.BPF.ISA.Thms

/-! Fixed bytes and negative syntax vectors. The Linux examples are prefixes
of lib/test_bpf.c fixtures at v6.18, interpreted only as instruction data. -/

namespace Silmaril.Machine.BPF.ISA

namespace Classic

-- Linux "tcpdump port 22", first two instructions.
private def ether : List Insn := [.loadAbs .h 12, .jump .eq (.k 0x86dd) 0 8]

example : toBytes .little ether =
    [0x28, 0, 0, 0, 12, 0, 0, 0, 0x15, 0, 0, 8, 0xdd, 0x86, 0, 0] := by decide +kernel

example : fromBytes .big
    [0, 0x28, 0, 0, 0, 0, 0, 12, 0, 0x15, 0, 8, 0, 0, 0x86, 0xdd] = some ether := by
  decide +kernel

example : decodeLoose ⟨0x16, 9, 0, 42⟩ = some .retA := by decide +kernel
example : decode ⟨0x16, 9, 0, 42⟩ = none := by decide +kernel
example : decodeLoose ⟨0x104, 0, 0, 1⟩ = none := by decide +kernel
example : decodeLoose ⟨0x8c, 0, 0, 0⟩ = none := by decide +kernel
example : fromBytes .little [6, 0, 0, 0, 1, 0, 0] = none := by decide +kernel

end Classic

namespace Extended

-- RFC 9669 §3.1.
example : toBytes .little [.core (.alu .w64 .add 1 (.imm 0x11223344))] =
    [7, 1, 0, 0, 0x44, 0x33, 0x22, 0x11] := by decide +kernel

example : toBytes .big [.core (.alu .w64 .add 1 (.imm 0x11223344))] =
    [7, 0x10, 0, 0, 0x11, 0x22, 0x33, 0x44] := by decide +kernel

-- Linux "load 64-bit immediate", first two instructions in three slots.
private def wideMove : List Concrete :=
  [.core (.wide 1 (.literal 0x567800001234)), .core (.alu .w64 .mov 2 (.reg 1))]

example : toBytes .little wideMove =
    [0x18, 1, 0, 0, 0x34, 0x12, 0, 0,
     0, 0, 0, 0, 0x78, 0x56, 0, 0,
     0xbf, 0x12, 0, 0, 0, 0, 0, 0] := by decide +kernel

example : fromBytes .big .rfc9669 .disabled
    [0x18, 0x10, 0, 0, 0, 0, 0x12, 0x34,
     0, 0, 0, 0, 0, 0, 0x56, 0x78,
     0xbf, 0x21, 0, 0, 0, 0, 0, 0] = some wideMove := by decide +kernel

example : fromBytes .little .linux618 .all
    [0x85, 0, 0, 0, 1, 0, 0, 0,
     0x85, 0x10, 0, 0, 0xfe, 0xff, 0xff, 0xff,
     0x85, 0x20, 3, 0, 27, 0, 0, 0] =
    some [.helper 1, .core (.localCall (-2)), .kfunc ⟨27, 3⟩] := by decide +kernel

example : decode .rfc9669 .all [⟨0x85, 0, 2, 3, 27⟩] = none := by decide +kernel
example : decode .linux618 .all [⟨0x85, 0, 2, -1, 27⟩] = none := by decide +kernel
example : decode .linux618 .disabled [⟨0x85, 0, 0, 0, 1⟩] = none := by decide +kernel

-- MEMSX, including negative offsets. RFC 9669 §5.2.
example : decodeProgram .rfc9669 .all
    [⟨0x81, 1, 10, -4, 0⟩, ⟨0x89, 2, 10, -2, 0⟩, ⟨0x91, 3, 10, -1, 0⟩] =
    some [.core (.loadSigned .w 1 10 (-4)), .core (.loadSigned .h 2 10 (-2)),
      .core (.loadSigned .b 3 10 (-1))] := by decide +kernel

example : decodeProgram .rfc9669 .all
    [⟨0x3f, 2, 3, 1, 0⟩, ⟨0xbf, 1, 2, 32, 0⟩, ⟨0xdb, 10, 1, -8, 0xf1⟩] =
    some [.core (.alu .w64 .sdiv 2 (.reg 3)), .core (.movsx .w64 .w 1 2),
      .core (.atomic .w64 .cmpxchg 10 1 (-8))] := by decide +kernel

private def malformed : List (List Raw) := [
  [⟨0x00, 0, 0, 0, 0⟩],                          -- stray continuation
  [⟨0x18, 2, 0, 0, 1⟩],                          -- missing continuation
  [⟨0x18, 2, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0⟩],        -- reserved bits
  [⟨0x18, 2, 7, 0, 1⟩, ⟨0, 0, 0, 0, 0⟩],        -- unknown wide tag
  [⟨0x18, 2, 1, 0, 1⟩, ⟨0, 0, 0, 0, 9⟩],        -- unused map-fd high half
  [⟨0xb7, 11, 0, 0, 7⟩], [⟨0xbf, 1, 15, 0, 0⟩], -- invalid register
  [⟨0x85, 0, 3, 0, 5⟩], [⟨0x86, 0, 0, 0, 5⟩],   -- call source/class
  [⟨0x95, 0, 0, 0, 1⟩], [⟨0x8f, 0, 0, 0, 0⟩],   -- exit/neg padding
  [⟨0x37, 0, 0, 2, 3⟩], [⟨0xbc, 0, 1, 32, 0⟩],  -- DIV/MOVSX selector
  [⟨0xdf, 0, 0, 0, 32⟩], [⟨0xdc, 0, 0, 0, 8⟩],  -- swap mode/width
  [⟨0xcb, 1, 2, 0, 0⟩], [⟨0xdb, 1, 2, 0, 0xe0⟩], -- atomic size/modifier
  [⟨0xff, 0, 0, 0, 0⟩]]                          -- unassigned opcode

example : malformed.all (fun rs => (decodeProgram .linux618 .all rs).isNone) := by decide +kernel

example : fromBytes .little .linux618 .all [0x95, 0, 0, 0, 0, 0, 0, 0, 0] = none := by
  decide +kernel

end Extended
end Silmaril.Machine.BPF.ISA
