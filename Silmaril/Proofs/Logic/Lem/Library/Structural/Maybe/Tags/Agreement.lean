module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Tags.Linked
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Thms
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Transport the nullary constructor and the guards across the two allocations -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags.Proofs
open Core Shallow Structural.Source
set_option maxRecDepth 40000

variable {D : TypeModel} (h : (group old).Realizes D)
noncomputable section
variable (δ : TyEnv 1)

theorem rawEq (A : HOL.Pointed) :
    (eqRef h).apply (fun _ => A) = (lem_at% ToIsabelle.Basic.Example.eqRef [A]) := by lem_rfl

theorem equal_iff (x y : Input D (k := 0) δ) : equal h δ x y = true ↔ x = y := by
  unfold equal
  erw [rawEq]
  exact ToIsabelle.Basic.Example.eqRef_iff (@Ty.denote _ D δ (nominal 0)) x y

def zero {G : Datatype.Group (header old)} (e : G = group old)
    (ν τ : Fin 0 → Nat) (α : TyEnv 1) : @Val _ D α ((header old).self τ 0) :=
  let r : G.Realizes D := e.symm ▸ h
  cast (by cases e; rw [show ν = τ from Subsingleton.elim _ _]; rfl)
    (r.evalOp (G := G) (ν := ν) (c := tag e 0 (0 : Fin 2)) α .ctor)

theorem zero_eq {G : Datatype.Group (header old)} (e : G = group old)
    (ν τ : Fin 0 → Nat) (α : TyEnv 1) : zero h e ν τ α = reprAt h τ α none := by
  cases e; unfold zero
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _, show τ = Fin.elim0 from Subsingleton.elim _ _]; rfl

theorem rawZero : nothing h δ = zero h profile anchor sizes (params D (k := 0) δ) := by lem_rfl

theorem nothing_eq : nothing h δ = rep h (k := 0) δ none :=
  (rawZero h δ).trans (zero_eq h profile anchor sizes _)

def gate {G : Datatype.Group (header old)} (e : G = group old) (i : Fin 2) (x : Input D (k := 0) δ) :=
  if test (e.symm ▸ h) e sizes (params D (k := 0) δ) 0 i x then true else false

theorem gate_eq {G : Datatype.Group (header old)} (e : G = group old) (i : Fin 2) :
    gate h δ e i = gate h δ rfl i := by cases e; rfl

theorem hit_eq (i : Fin 2) : hitAt h δ i = hit h (k := 0) δ i :=
  (show hitAt h δ i = gate h δ profile i by lem_rfl).trans
    (((gate_eq h δ profile i).trans (gate_eq h δ Source.profile i).symm).trans (by lem_rfl))

theorem original (r : Comparison) :
    (ref h r).apply δ = if r.present then (justRef h).apply δ else (nothingRef h).apply δ := by
  rw [code, just_code, nothing_code]
  cases r <;> funext x <;> unfold rowsAt <;> simp only [hit_eq] <;> rfl

theorem agrees (r : Comparison) : (ref h r).apply δ = printed h δ r := by
  rw [original]
  funext x
  have n : negOp h = Bool.not := neg_eq h
  simp only [printed, nothing_eq, n]
  have eq := equal_iff h δ x (rep h (k := 0) δ none)
  cases r <;> simp only [Comparison.present, Bool.false_eq_true, ↓reduceIte]
  · apply Bool.eq_iff_iff.mpr
    refine (just_iff h δ x).trans ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr eq.symm
  · exact Bool.eq_iff_iff.mpr ((nothing_iff h δ x).trans eq.symm)

end
end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags.Proofs
