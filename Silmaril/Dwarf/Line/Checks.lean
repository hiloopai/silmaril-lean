module

import Silmaril.Dwarf.Line.Thms
import Silmaril.Dwarf.Line.FileChecks
import Silmaril.Dwarf.Line.Attribution.Checks

/-! # Kernel checks of the DWARF line machine and source contract -/

namespace Silmaril.Dwarf.Line.Checks

def h : Header :=
  ⟨.v4, 1, 4, 3, true, -5, 14, 13, #[[46]], #[{ name := [97] }], none, #[]⟩

def ops : List Op :=
  [.setAddress 16, .prologueEnd, .setDiscriminator 3, .copy, .advanceLine 8, .copy,
   .advancePC 2, .advanceLine (-7), .copy, .advancePC 1, .endSequence,
   .setAddress 8, .advanceLine (-1), .copy, .fixedAdvancePC 1, .endSequence,
   .setAddress 16, .copy, .fixedAdvancePC 2, .endSequence]

def src (n : Nat) : Option Source := some ⟨⟨[46], [], [97]⟩, n, 0, 0⟩

/-- Hand-assigned origins. In particular the second sequence precedes the
first in memory, and two origins are live at operation (16,2). -/
def origin (p : PC) : List (Option Source) :=
  if p.address == 8 then [none]
  else if p.address == 16 then [src 1, src (if p.opIndex == 2 then 2 else 9)]
  else if p.address == 18 then [src 2]
  else []

def domain : List PC := [⟨8, 0⟩, ⟨9, 0⟩, ⟨16, 0⟩, ⟨16, 2⟩, ⟨18, 0⟩, ⟨20, 0⟩]

def accepts (reference : PC → List (Option Source)) : Bool :=
  match run h ops with
  | .error _ => false
  | .ok m => validate m.entries domain reference

theorem truth : accepts origin = true := by decide +kernel
theorem missing : accepts (fun p => (origin p).take 1) = false := by decide +kernel
theorem extra : accepts (fun p => src 42 :: origin p) = false := by decide +kernel

def flags : List (Bool × Nat) :=
  match run h ops with
  | .error _ => []
  | .ok m => (events m.entries ⟨16, 0⟩).map fun r => (r.regs.prologueEnd, r.regs.discriminator)

theorem boundaries : flags = [(true, 3), (false, 0), (false, 0)] := by decide +kernel

/-- Two coincident rows, then a third from a separate sequence. -/
def points : List Row :=
  let key : FileKey := ⟨[46], [], [97]⟩
  let r : Registers := { pc := ⟨16, 0⟩, isStmt := true }
  [⟨{ r with prologueEnd := true, discriminator := 3 }, key⟩, ⟨{ r with line := 9 }, key⟩,
   ⟨r, key⟩]

def checkPoints (rows : List Row) : Bool :=
  match run h ops with
  | .error _ => false
  | .ok m => validateEvents m.entries [⟨16, 0⟩] (fun _ => rows)

theorem exactPoints : checkPoints points = true := by decide +kernel
theorem lostPoint : checkPoints points.tail = false := by decide +kernel

def fault (instructions : List Op) : Option Fault :=
  match run h instructions with
  | .error e => some e
  | .ok _ => none

theorem decreasing : fault [.setAddress 7, .setAddress 6] = some .backwards := by decide +kernel
theorem slotRewind : fault [.advancePC 1, .fixedAdvancePC 0] = some .backwards := by decide +kernel
theorem stopRewind : fault [.advancePC 1, .copy, .endSequence] = some .backwards := by decide +kernel
theorem overflow : fault [.setAddress 255, .advancePC 3] = some .addressOverflow := by decide +kernel
theorem underflow : fault [.advanceLine (-2)] = some .lineUnderflow := by decide +kernel
theorem unclosed : fault [.copy] = some .unterminated := by decide +kernel
theorem v4Zero : fault [.setFile 0, .copy] = some .badFile := by decide +kernel
theorem dynamicFile : fault [.defineFile { name := [98] }, .endSequence,
  .setFile 2, .copy, .endSequence] = none := by decide +kernel

def opcodeError (bs : List UInt8) : Option Error :=
  match program .little h (.ofBytes ⟨bs.toArray⟩) with
  | .error e => some e
  | .ok _ => none

theorem unknown : opcodeError [0, 1, 90] = some (.unsupported "extended opcode" 90) := by decide +kernel
theorem short : opcodeError [0, 1, 2, 7] = some (.wire .truncated) := by decide +kernel
theorem long : opcodeError [0, 2, 1, 7] = some (.malformed "subrecord length") := by decide +kernel

/-- A compact v5 table with an explicitly selected file zero, one directory
and a DW_FORM_line_strp name. The opcode base is five. -/
def tiny : List UInt8 :=
  [43, 0, 0, 0, 5, 0, 1, 0, 24, 0, 0, 0,
   1, 1, 255, 0, 1, 5, 0, 1, 1, 1,
   1, 1, 8, 1, 46, 0,
   1, 1, 31, 1, 0, 0, 0, 0,
   4, 0, 0, 2, 2, 10, 5, 6, 0, 1, 1]

def context : Context := {
  endian := .little, v4AddressSize := 8, v4CompDir := [],
  sections := fun
    | .lineStr => some ⟨#[97, 0]⟩
    | _ => none }

def checkedTiny : Bool :=
  match decode context (.ofBytes ⟨(tiny ++ [255]).toArray⟩) with
  | .error _ => false
  | .ok (t, rest) =>
    rest.remaining == 1 &&
    t.validate [⟨10, 0⟩, ⟨11, 0⟩] (fun p => if p.address == 10 then [src 1] else [])

theorem tiny_ok : checkedTiny = true := by decide +kernel

/-- Big-endian DWARF64 v4. Both length fields are eight bytes,
but the CU address width is two. Opcode 2 is a special opcode. -/
def legacy : List UInt8 :=
  [255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 34, 0, 4, 0, 0, 0, 0, 0, 0, 0, 14,
   1, 1, 1, 0, 1, 2, 0, 0, 97, 0, 0, 0, 0, 0,
   0, 3, 2, 1, 2, 2, 3, 0, 1, 1]

def checkedLegacy : Bool :=
  let ctx : Context := ⟨.big, 2, [46], fun _ => none, none, false⟩
  match decode ctx (.ofBytes ⟨legacy.toArray⟩) with
  | .error _ => false
  | .ok (t, rest) =>
    rest.remaining == 0 && t.format == .dwarf64 && (t.lookup ⟨258, 1⟩).isNone &&
    t.validate [⟨258, 0⟩, ⟨259, 0⟩] (fun p => if p.address == 258 then [src 1] else [])

theorem legacy_ok : checkedLegacy = true := by decide +kernel

def decodeError (ctx : Context) (bs : List UInt8) : Option Error :=
  match decode ctx (.ofBytes ⟨bs.toArray⟩) with
  | .error e => some e
  | .ok _ => none

theorem missingStrings :
    decodeError { context with sections := fun _ => none } tiny = some (.wire .missingSection) :=
  by decide +kernel

/-- Supplementary names must not come from the primary string section. -/
def supplementary : Bool :=
  let ctx := { context with sections := fun _ => some ⟨#[98, 0]⟩,
                            supplementaryStrings := some ⟨#[97, 0]⟩ }
  match decode ctx (.ofBytes ⟨(tiny.set 30 0x1d).toArray⟩) with
  | .error _ => false
  | .ok (t, _) => t.validate [⟨10, 0⟩] (fun _ => [src 1])

theorem readsSupplement : supplementary = true := by decide +kernel

theorem noSupplement :
    decodeError context (tiny.set 30 0x1d) = some (.wire .missingSection) := by decide +kernel

theorem truncatedHeader :
    decodeError context (tiny.set 8 23) = some (.wire .truncated) := by decide +kernel

theorem extraHeader :
    decodeError context (tiny.set 8 25) = some (.malformed "subrecord length") := by decide +kernel

theorem badVersion :
    decodeError context (tiny.set 4 6) = some (.unsupported "line version" 6) := by decide +kernel

end Silmaril.Dwarf.Line.Checks
