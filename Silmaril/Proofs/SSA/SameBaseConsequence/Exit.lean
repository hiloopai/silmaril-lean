module

public import Silmaril.SSA.SameBaseConsequence.Models

/-! # Relational runs and equality of germs -/

public section

namespace Silmaril.Proofs.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Filter
open _root_.SSA _root_.SSA.TypeModel
open Silmaril.SSA.SameBaseConsequence Silmaril.SSA.SameBaseConsequence.Orbit

universe u
private abbrev One := PUnit.{u+1}
private abbrev State := Count.{u}
private abbrev Output := One.{u} ⊕ State.{u}

private def pick (n : ℕ) : One.{u} ⟶ One.{u} × State.{u} := ↾fun d => (d, ⟨n⟩)
private def forever : One.{u} × State.{u} ⟶ Output.{u} := ↾fun p => Sum.inr ⟨p.2.down + 1⟩

section

variable (K : IndexedElgotFreyd.{u} (Type u)) (g : K.Hom Count.{u} (PUnit.{u+1} ⊕ Count.{u}))

private theorem number (n : ℕ) (d : One.{u}) :
    (standard K g).interpP (numeral n) d = (⟨n⟩ : State.{u}) := by
  induction n with
  | zero => rw [numeral, Interp.interpP]; rfl
  | succ n ih =>
    rw [numeral, Interp.interpP]
    exact congrArg (fun a : State.{u} => (⟨a.down + 1⟩ : State.{u})) ih

private theorem pick_input (n : ℕ) : input (standard K g) n = pick n :=
  ConcreteCategory.hom_ext _ _ fun d => congrArg (Prod.mk d) (number K g n d)

private theorem advance_map : (standard K g).interpP advance = forever.{u} := by
  simp only [advance, Interp.interpP, Interp.var_z]
  rfl

private theorem test_standard (n : ℕ) :
    (categorical (Type u)).Sat ⟨K, standard K g⟩ (test n) ↔
      K.reidx (pick n) (K.reidx (snd One State) g) = K.reidx (pick n) (K.pure forever) := by
  rw [sat_test, step_eval, pick_input, advance_map]
  rfl

private theorem loop_standard :
    (categorical (Type u)).Sat ⟨K, standard K g⟩ conclusion ↔
      K.reidx (pick 0) (K.iter (K.reidx (snd One State) g)) =
        K.reidx (pick 0) (K.iter (K.pure forever)) := by
  rw [sat_conclusion, step_eval, pick_input, advance_map]
  rfl

end

theorem coordinate_test (k n : ℕ) :
    (categorical (Type u)).Sat (coordinate k) (test n) ↔ n ≠ k := by
  refine (test_standard rel (Rel.pure (exitAt k)) n).trans ?_
  change (fun _ : One.{u} => {exitAt k ⟨n⟩} : One.{u} → Set Output.{u}) =
    (fun _ => {Sum.inr ⟨n + 1⟩}) ↔ _
  by_cases h : n = k
  · simp [exitAt, h, funext_iff]
  · simp [exitAt, h]

private theorem reaches (k i : ℕ) (le : i ≤ k) :
    Rel.Run (fun p : One.{u} × State.{u} => {exitAt k p.2}) .unit ⟨i⟩ .unit := by
  induction le using Nat.decreasingInduction with
  | self => exact .done (by simp [exitAt])
  | of_succ i hi ih => exact .step (by simp [exitAt, Nat.ne_of_lt hi]) ih

private theorem misses (x : State.{u}) (y : One.{u}) :
    ¬ Rel.Run (Rel.pure forever) .unit x y := by
  intro h
  induction h with
  | done h => cases h
  | step _ _ ih => exact ih

theorem coordinate_fails (k : ℕ) : ¬ (categorical (Type u)).Sat (coordinate k) conclusion := by
  intro e
  have h := (loop_standard rel (Rel.pure (exitAt k))).mp e
  have eq := congrFun h PUnit.unit
  exact misses ⟨0⟩ .unit (Set.ext_iff.mp eq .unit |>.mp (reaches k 0 (Nat.zero_le k)))

theorem moving_test (n : ℕ) : (categorical (Type u)).Sat movingExit (test n) := by
  apply (test_standard movingExit.bg (movingExit.interp.eop ()) n).mpr
  apply Germ.coe_eq.mpr
  refine eventually_atTop.mpr ⟨n + 1, fun k hk => ?_⟩
  exact (test_standard rel (Rel.pure (exitAt k)) n).mp ((coordinate_test k n).mpr (Nat.ne_of_lt hk))

theorem moving_fails : ¬ (categorical (Type u)).Sat movingExit conclusion := by
  intro e
  have h := (loop_standard movingExit.bg (movingExit.interp.eop ())).mp e
  obtain ⟨k, hk⟩ := (Germ.coe_eq.mp h).exists
  exact coordinate_fails k ((loop_standard rel (Rel.pure (exitAt k))).mpr hk)

end Silmaril.Proofs.SSA.SameBaseConsequence
