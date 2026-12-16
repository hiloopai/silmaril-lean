module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Range.Defs

/-! # Updating an ambient range resource without splitting overlapping spans -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg Silmaril.X86.MemoryModel.Tso

variable {V T : Type} {r f w : Heap V} {c : Bulk.Call}

theorem covers (own : Owns r c) : Covers (domain r) c := by
  constructor
  · intro i hi
    exact reads_of_writes own.dst _ (by unfold In; omega)
  · intro x src i hi
    exact own.src x src _ (by unfold In; omega)

private theorem patch_owns (own : Owns r c) (v : Nat → V) :
    Owns (patch r c.dst c.count v) c := by
  constructor
  · intro x hx
    exact ⟨v x, by simp [patch, hx]⟩
  · intro a src x hx
    by_cases hit : In c.dst c.count x
    · exact ⟨byte whole (v x), by simp [patch, hit]⟩
    · simpa [patch, hit] using own.src a src x hx

theorem patch_returns {policy : T → Mem → Bulk.Policy} {t : T} {h u : Mem}
    (project : Option Byte → V) (own : Owns r c) (join : Join r f w)
    (start : Agrees r (project ∘ h)) (ret : Returns (domain r) policy t c h u) :
    let v := project ∘ Bulk.paint (c.op.input some) c.dst 0 c.count h
    let r' := patch r c.dst c.count v
    Join r' f (patch w c.dst c.count v) ∧ Owns r' c ∧ Agrees r' (project ∘ u) := by
  intro v r'
  obtain ⟨m, ok, eq⟩ := ret
  obtain ⟨_, _, rfl⟩ := (Bulk.spec_ok ..).mp ok
  change Agree (domain r) u (Bulk.paint (c.op.input some) c.dst 0 c.count h) at eq
  refine ⟨patch_frame join own.dst v, patch_owns own v, ?_⟩
  intro x a ha
  by_cases hit : In c.dst c.count x
  · have hx := reads_of_writes own.dst x hit
    change (if In c.dst c.count x then some (byte whole (v x)) else r.get x) = some a at ha
    rw [ite_eq_left hit, Option.some.injEq] at ha
    subst a
    exact congrArg project (eq x hx).symm
  · simp only [r', patch, hit, ↓reduceIte] at ha
    have keep := eq x ⟨a, ha⟩
    rw [Bulk.outside _ _ _ _ _ (by unfold In at hit; omega)] at keep
    exact (start x a ha).trans (congrArg project keep.symm)

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs
