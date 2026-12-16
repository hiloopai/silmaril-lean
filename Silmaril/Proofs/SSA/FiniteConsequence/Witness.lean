module

public import Silmaril.SSA.FiniteConsequence.Example

/-! # The two closed loops have the same returns but different ideals -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open CategoryTheory _root_.SSA _root_.SSA.TypeModel Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.FiniteConsequence Freeze

universe u
private abbrev Dom := PUnit.{u+1} × Count.{u}
private abbrev Cod := PUnit.{u+1} ⊕ Count.{u}
private def tick (n : Count.{u}) : Count.{u} := ⟨n.down + 1⟩
private def choose (x : Argument) : Dom.{u} → Count.{u} := witness.interp.interpP x
private def entry (d : PUnit.{u+1}) : Dom.{u} := (d, ⟨0⟩)

private theorem current_map : choose.{u} current = Prod.snd := by
  simp only [choose, current, Interp.interpP, Interp.var_z]; rfl

private theorem initial_map : choose.{u} initial = fun _ => ⟨0⟩ := by
  simp only [choose, initial, Interp.interpP]; rfl

private theorem successor_map : choose.{u} successor = tick ∘ Prod.snd := by
  simp only [choose, successor, current, Interp.interpP, Interp.var_z]; rfl

theorem witness_invariant : (categorical (Type u)).Sat witness invariant := by
  apply (sat_invariant witness.interp).mpr
  rw [call_eval, call_eval]
  change Arrow.reidx (choose successor) probe = Arrow.reidx (choose current) probe
  refine Arrow.ext rfl fun X => ?_
  change (choose successor '' X).Finite ↔ (choose current '' X).Finite
  rw [current_map, successor_map, Set.image_comp]
  have inj : Function.Injective tick.{u} := fun ⟨_⟩ ⟨_⟩ e =>
    congrArg ULift.up (Nat.succ.inj (congrArg ULift.down e))
  exact Set.finite_image_iff inj.injOn

private def machine (x : Argument) : Arrow Dom.{u} Cod.{u} :=
  (Arrow.reidx (choose x) probe).bind (Arrow.pure (route tick))

private theorem result_eq (x : Argument) : result.{u} x = Arrow.reidx entry (machine x).iter := by
  unfold result
  rw [program_eval, body_eval, call_eval]
  simp only [input, numeral, Interp.interpP]
  rfl

private theorem visits (x : Argument) (n : ℕ) :
    Arrow.Visits (machine.{u} x).ret (entry '' Set.univ) .unit ⟨n⟩ := by
  induction n with
  | zero => exact .start ⟨.unit, Set.mem_univ _, rfl⟩
  | succ n ih => exact .more ih ⟨.inr ⟨0⟩, Set.mem_univ _, rfl⟩

private theorem all_states (x : Argument) :
    Arrow.reachable (machine.{u} x).ret (entry '' Set.univ) = Set.univ :=
  Set.eq_univ_of_forall fun ⟨.unit, ⟨n⟩⟩ => visits x n

theorem small_iff (x : Argument) :
    (result.{u} x).small Set.univ ↔
      (Set.range (witness.interp.interpP x : PUnit.{u+1} × Count.{u} → Count.{u})).Finite := by
  rw [result_eq]
  change (choose x '' Arrow.reachable (machine x).ret (entry '' Set.univ)).Finite ∧ True ↔ _
  rw [all_states, Set.image_univ, and_true]
  rfl

theorem current_large : ¬ (result.{u} current).small Set.univ := by
  rw [small_iff]
  change ¬ (Set.range (choose current)).Finite
  rw [current_map]
  have e : Set.range (Prod.snd : Dom.{u} → Count.{u}) = Set.univ :=
    Set.eq_univ_of_forall fun a => ⟨(.unit, a), rfl⟩
  rw [e]
  exact Set.infinite_univ

theorem initial_small : (result.{u} initial).small Set.univ := by
  rw [small_iff]
  change (Set.range (choose initial)).Finite
  rw [initial_map]
  exact (Set.finite_singleton _).subset (fun _ ⟨_, h⟩ => h.symm)

theorem result_returns (x : Argument) : (result.{u} x).ret .unit = Set.univ := by
  rw [result_eq]
  apply Set.eq_univ_of_forall
  intro b
  exact Rel.Run.done ⟨.inl b, Set.mem_univ _, rfl⟩

end Silmaril.Proofs.SSA.FiniteConsequence
