module

import Silmaril.X86.Datatype.Catalog.Thms

open Silmaril.X86.Datatype
open Silmaril.Numeric.Ieee754

/-! ## One AVX image, four readings -/

private def avxD := Layout.ints .dword 8
private def avxS := Layout.full .single 8
private def avxP := Layout.full .double 4

example : (Group.avx.row? 3).map Row.layout = some avxD ∧
    (Group.avx.row? 7).map Row.layout = some avxS ∧
    (Group.avx.row? 8).map Row.layout = some avxP := by decide +kernel

-- The low dword is negative zero in binary32. The low qword is a different binary64 payload.
private def image := 0x3FF0000080000000#256

example : avxD.decode? .diagram .signed image ⟨0, by decide⟩ = some (.integer (-2147483648)) ∧
    avxD.decode? .diagram .unsigned image ⟨0, by decide⟩ = some (.integer 2147483648) ∧
    avxS.decode? .diagram .signed image ⟨0, by decide⟩ = some (.single ⟨0x80000000⟩) ∧
    avxP.decode? .diagram .signed image ⟨0, by decide⟩ = some (.double ⟨0x3FF0000080000000⟩) :=
  by decide +kernel

example : (Layout.sint .byte).decode? .diagram .unsigned 0xFF ⟨0, by decide⟩ =
    some (.integer (-1)) := by decide +kernel

/-! ## Inactive slots, reservations and per-row availability -/

private def scalarS := Layout.low .single 8

example : scalarS.valid .diagram image ∧
    scalarS.decode? .diagram .signed image ⟨1, by decide⟩ = none ∧
    scalarS.issue? { Profile.diagram with inactive := .mustBeZero } image =
      some .reservedEncoding := by decide +kernel

example : scalarS.put .signed image ⟨0, by decide⟩ (⟨0x7FC00001⟩ : Binary32) =
    0x3FF000007FC00001 := by decide +kernel

example : scalarS.bytes.ofBytes .big (scalarS.bytes.toBytes .big image) = image :=
  scalarS.bytes.ofBytes_toBytes .big image

private def mv : Row := ⟨.mvex, ⟨0, by decide⟩⟩
private def ev : Row := ⟨.evex, ⟨2, by decide⟩⟩

-- Illustrative premises only. No CPU detection.
private def revision : Implementation := fun r =>
  if r.group == .mvex then { availability := .unimplemented }
  else { availability := .available, reserved := fun x => x.toNat == 15 }

example : mv.layout = ev.layout ∧ mv ≠ ev ∧
    mv.layout.issue? (revision mv) 0 = some .unimplemented ∧
    ev.layout.issue? (revision ev) 0 = none ∧
    ev.layout.issue? (revision ev) 15 = some .reservedEncoding ∧
    ev.layout.decode? (revision ev) .unsigned 15 ⟨0, by decide⟩ = none :=
  by decide +kernel

example : ev.layout.issue? { availability := .reservedFormat } 0 = some .reservedFormat ∧
    ev.layout.issue? { availability := .featureDisabled } 0 = some .featureDisabled :=
  by decide +kernel

/-! ## Non-payload bits, malformed digits and extended precision -/

private def digit := Layout.full (.decimal .unpacked) 1
private def pair := Layout.full (.decimal .pair) 1
private def decimal80 := Layout.full (.decimal .x87) 1

example : digit.decode? .diagram .unsigned 0xA9 ⟨0, by decide⟩ = some (.decimal false ⟨9, 0⟩) ∧
    digit.issue? { Profile.diagram with bcdUnused := .mustBeZero } 0xA9 = some .reservedEncoding ∧
    pair.issue? .diagram 0xA9 = some .invalidDigit ∧
    pair.decode? .diagram .unsigned 0x99 ⟨0, by decide⟩ = some (.decimal false ⟨99, 0⟩) :=
  by decide +kernel

example : decimal80.decode? .diagram .signed 0xFF123456789012345678 ⟨0, by decide⟩ =
    some (.decimal true ⟨123456789012345678, 0⟩) ∧
    decimal80.decode? .diagram .signed 0x80000000000000000000 ⟨0, by decide⟩ =
      some (.decimal true ⟨0, 0⟩) ∧
    decimal80.issue? .diagram 0xFFFFC000000000000000 = some .decimalIndefinite :=
  by decide +kernel

private def extended := Layout.full .extended 1

example : extended.issue? .diagram 0x00010000000000000000 = some .unsupportedExtended ∧
    extended.decode? .diagram .signed 0x00008000000000000000 ⟨0, by decide⟩ =
      some (.extended ⟨0, 0x8000000000000000⟩) := by decide +kernel

example (x : BitVec 80) : extended.pack .signed (extended.get .signed x) = x :=
  extended.pack_get .signed x

example : (Layout.full .half 4).decode? .diagram .unsigned 0x7C01 ⟨0, by decide⟩ =
    some (.half ⟨0x7C01⟩) := by decide +kernel
