module

public import Silmaril.Dwarf.Frame.Decoder.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Grammar
import Silmaril.Proofs.Dwarf.Frame.Instructions

public section
namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Decode

private theorem edits_iff (pos : Nat) (ops : List Instr) (edits : List Edit) :
    ops.mapM (initialEdit pos) = .ok edits ↔ ops = edits.map Instr.edit := by
  induction ops generalizing edits with
  | nil => cases edits <;> simp [pure, Except.pure]
  | cons i ops ih =>
    rw [List.mapM_cons]
    cases i <;> cases edits <;> simp [initialEdit, bind, Except.bind, pure, Except.pure]
    all_goals cases h : ops.mapM (initialEdit pos) <;> simp_all

private theorem bind_ok {α β ε : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

private theorem map_ok {α β ε : Type} (x : Except ε α) (f : α → β) (b : β) :
    x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]

private theorem mapped_error {α ε ε' : Type} (x : Except ε α) (f : ε → ε') (a : α) :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem common_iff (e : Wire.Endian) (legacy : Option Width) (item : Entry) (cie : Cie) :
    common e legacy item = .ok cie ↔ CommonBytes e legacy item cie := by
  unfold CommonBytes
  simp only [common, bind_ok, map_ok, mapped_error, edits_iff, program_iff]
  constructor
  · rintro ⟨⟨⟨w, code, data, ret⟩, c⟩, hh, ops, hs, edits, rfl, init, hi, rfl⟩
    exact ⟨c, hh, hs, init, hi⟩
  · rintro ⟨c, hh, hs, init, hi⟩
    exact ⟨_, hh, _, hs, cie.initial, rfl, init, hi, rfl⟩

theorem fields_iff (e : Wire.Endian) (item : Entry) (cie : Cie) (start size : Nat)
    (ops : List Instr) :
    fields e item cie = .ok (start, size, ops) ↔ FrameBytes e item ⟨cie, start, size, ops⟩ := by
  simp only [FrameBytes]
  have hw : cie.width.bytes ∈ [1, 2, 4, 8] := by cases cie.width <;> decide
  unfold fields aligned
  split
  · rename_i align
    simp only [Except.bind, Grammar.field_ok, Wire.address_iff, hw, true_and,
      map_ok, program_iff, Prod.mk.injEq, align.1, align.2]
    constructor
    · rintro ⟨_, m, ha, _, c, hb, _, hp, rfl, rfl, rfl⟩
      exact ⟨m, c, ha, hb, hp⟩
    · rintro ⟨m, c, ha, hb, hp⟩
      exact ⟨_, m, ha, _, c, hb, _, hp, rfl, rfl, rfl⟩
  · simp only [Except.bind, reduceCtorEq, false_iff]
    grind

end Silmaril.Proofs.Dwarf.Frame
