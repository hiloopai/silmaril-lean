module

import Silmaril.Data.Layout.Relations.Bag

/-! Concrete declarations, profile contrasts and a typed bag import. -/

namespace Silmaril.Data.Layout.Relations.Checks

open Silmaril.Data.Layout

private def i32 : Ty := .integer .int false
private def s8 : Ty := .integer .char false
private def u8 : Ty := .integer .char true
private def cLong : Ty := .integer .long false

private def cell : Ty := .record .struct "Cell" [("lead", s8), ("payload", i32), ("tail", s8)]
private def choice : Ty := .record .union "Choice" [("number", i32), ("raw", .array 5 s8)]
private def mode : Ty := .enum "Mode" [⟨"off", -1⟩, ⟨"on", 1⟩]
private def packet : Ty := .record .struct "Packet"
  [("lead", u8), ("cells", .array 2 cell), ("choice", choice), ("mode", mode), ("tail", u8)]

private def packetRenamed : Ty := .record .struct "dst_Packet" [
  ("dst_lead", u8),
  ("dst_cells", .array 2 (.record .struct "dst_Cell"
    [("dst_lead", s8), ("dst_payload", i32), ("dst_tail", s8)])),
  ("dst_choice", .record .union "dst_Choice" [("dst_number", i32), ("dst_raw", .array 5 s8)]),
  ("dst_mode", .enum "dst_Mode" [⟨"dst_off", -1⟩, ⟨"dst_on", 1⟩]),
  ("dst_tail", u8)]

private def rename : Names :=
  let addPrefix : String → String := ("dst_" ++ ·)
  ⟨addPrefix, fun _ => addPrefix, fun _ => addPrefix⟩

private def ilp32 : AbiProfile := ⟨i386Ilp32, i386Ilp32_wf, .int32⟩

private def profiles : List (AbiProfile × AbiProfile) :=
  [(sysvLP64, sysvLP64), (ilp32, ilp32), (sysvLP64, ilp32)]

theorem packet_check : checkProfiles rename profiles packet packetRenamed = true := by decide

theorem packet_agrees :
    Structural rename packet packetRenamed ∧
      LayoutRelated sysvLP64 ilp32 packet packetRenamed :=
  ⟨(checkProfiles_sound packet_check).2.1,
    (checkProfiles_sound packet_check).2.2 (sysvLP64, ilp32) (by simp [profiles])⟩

private def offsets (o : Observation) : Option (List Nat) :=
  o.aggregate.map fun (_, slots) => slots.map Slot.off

theorem packet_layout :
    (layout sysvLP64 packet).map (fun l => (l.root.shape, offsets l.root, l.root.directPadding)) =
      some (⟨44, 4⟩, some [0, 4, 28, 36, 40], [1, 2, 3, 41, 42, 43]) := by decide

theorem packet_nested :
    (layout sysvLP64 packet).map (fun l => l.preorder.map (·.shape)) =
      some [⟨44, 4⟩, ⟨1, 1⟩, ⟨24, 4⟩, ⟨12, 4⟩, ⟨1, 1⟩, ⟨4, 4⟩, ⟨1, 1⟩,
        ⟨8, 4⟩, ⟨4, 4⟩, ⟨5, 1⟩, ⟨1, 1⟩, ⟨4, 4⟩, ⟨1, 1⟩] := by decide

theorem cell_layout :
    (layout sysvLP64 cell).map (fun l => (l.root.shape, offsets l.root, l.root.directPadding)) =
      some (⟨12, 4⟩, some [0, 4, 8], [1, 2, 3, 9, 10, 11]) := by decide

theorem choice_layout :
    (layout sysvLP64 choice).map (fun l => (l.root.shape, offsets l.root, l.root.directPadding)) =
      some (⟨8, 4⟩, some [0, 0], [5, 6, 7]) := by decide

/-- Start of the array, plus one element stride, plus the payload offset. -/
private def secondPayloadOffset : Option Nat := do
  let l ← layout sysvLP64 packet
  let (_, outer) ← l.root.aggregate
  let cells ← outer[1]?
  let cellObs ← l.preorder[3]?
  let (_, members) ← cellObs.aggregate
  let payload ← members[1]?
  return cells.off + cellObs.shape.size + payload.off

theorem second_payload_offset : secondPayloadOffset = some 20 := by decide

theorem long_structural : Structural Names.exact cLong cLong := .integer _ _

theorem long_same_profile :
    checkProfiles Names.exact [(sysvLP64, sysvLP64), (ilp32, ilp32)] cLong cLong = true := by decide

theorem long_mixed_profile_rejected :
    checkProfiles Names.exact [(sysvLP64, ilp32)] cLong cLong = false := by decide

theorem long_layout_disagrees : ¬ LayoutRelated sysvLP64 ilp32 cLong cLong := by
  rintro ⟨_, left, right⟩
  cases left with
  | integer knownLeft _ =>
    cases right with
    | integer knownRight _ =>
      simp [sysvLP64, ilp32, IntegerRank.kind, sysvX86_64, i386Ilp32] at knownLeft knownRight
      exact (by decide : (⟨8, 8⟩ : Shape) ≠ ⟨4, 4⟩) (knownLeft.trans knownRight.symm)

theorem reordered_fields_rejected :
    structuralCheck Names.exact choice
      (.record .union "Choice" [("raw", .array 5 s8), ("number", i32)]) = false := by decide

theorem changed_enumerator_rejected :
    structuralCheck Names.exact mode (.enum "Mode" [⟨"off", -1⟩, ⟨"on", 2⟩]) = false := by decide

theorem unsupported_enum_policy_rejected :
    layout { sysvLP64 with enums := .unsupported } packet = none := by decide

theorem out_of_range_enum_rejected :
    layout sysvLP64 (.enum "Mode" [⟨"tooLarge", 2147483648⟩]) = none := by decide

theorem malformed_objects_rejected :
    layout sysvLP64 (.array 0 cell) = none ∧
    layout sysvLP64 (.record .struct "Empty" []) = none ∧
    layout sysvLP64 (.record .struct "Repeated" [("x", i32), ("x", i32)]) = none ∧
    layout sysvLP64 (.enum "Repeated" [⟨"x", 0⟩, ⟨"x", 1⟩]) = none := by decide

theorem empty_profiles_rejected : checkProfiles rename [] packet packetRenamed = false := by decide

open Silmaril.Semantics.ModuleTranslation.CrossVocabulary

private abbrev bagSyntax : Syntax where
  Ty := Ty
  Decl := ⟨fun _ => String⟩
  Body := ⟨fun _ => Unit⟩

private def shape : BagShape where
  definitions := [(⟨0, 0⟩, "wrapper")]
  wires := []
  imports := [(⟨"consume", (⟨0, 0⟩, 0), none⟩, "consume")]
  exports := []
  types := ["Packet"]
  state := []

private def bag (payload : Ty) : Bag shape bagSyntax where
  types := fun _ => payload
  state := Fin.elim0
  imports := fun _ => ⟨⟨[payload], []⟩, "read-only"⟩
  exports := Fin.elim0
  definitions := fun _ => ⟨⟨[payload], []⟩, "read-only", ()⟩

private def arrow : Arrow bagSyntax bagSyntax where
  types := abiTypes rename sysvLP64 ilp32
  declarations := ⟨{pair | (pair.1.1, pair.2.1) ∈ Profile.rel (abiTypes rename sysvLP64 ilp32) ∧
    pair.1.2 = pair.2.2}, fun _ h => h.1⟩
  bodies := ⟨{pair | (pair.1.1, pair.2.1) ∈ Profile.rel (abiTypes rename sysvLP64 ilp32)},
    fun _ h => h⟩

theorem typed_bag_import : (bag packet, bag packetRenamed) ∈ Bag.rel arrow := by
  have htype := mem_abiTypes_of_checkProfiles packet_check (p := sysvLP64) (q := ilp32)
    (by simp [profiles])
  have hprofile : (⟨[packet], []⟩, ⟨[packetRenamed], []⟩) ∈ Profile.rel arrow.types :=
    ⟨.cons htype .nil, .nil⟩
  exact ⟨fun _ => htype, fun i => Fin.elim0 i, fun _ => ⟨hprofile, rfl⟩, fun i => Fin.elim0 i,
    fun _ => ⟨⟨hprofile, rfl⟩, hprofile⟩⟩

end Silmaril.Data.Layout.Relations.Checks
