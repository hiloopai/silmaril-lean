module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
public import Silmaril.Semantics.Pomset.Split.Thms
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# Proofs: pomsets with footsteps are finite and series-parallel (Prop. 3.5)
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem fp_finite_events {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FP P Λ s) : Finite P.E := by
  induction h with
  | act P e he =>
    have : Subsingleton P.E := ⟨fun a b => (he a).trans (he b).symm⟩
    infer_instance
  | seq P D _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have : Finite {a // D a} := ih₁
    have : Finite {a // ¬ D a} := ih₂
    classical exact Finite.of_equiv _ (Equiv.sumCompl D)
  | par P D _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have : Finite {a // D a} := ih₁
    have : Finite {a // ¬ D a} := ih₂
    classical exact Finite.of_equiv _ (Equiv.sumCompl D)

theorem fp_sp {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : SP P := by
  induction h with
  | act P e he => exact SP.linear P fun a b => Or.inl (Or.inl ((he a).trans (he b).symm))
  | seq P D hD _ _ _ _ h₁ _ _ ih₁ ih₂ => exact SP.seq P D hD (fp_finite_events h₁) ih₁ ih₂
  | par P D hD _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact SP.par P D hD ih₁ ih₂

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
