module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Composition

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C D : SCType}

set_option backward.isDefEq.respectTransparency false in
theorem lower_purePair_of {a b : LetParIter.Tm ν Instr n}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (ha : ∃ x, (lower da γ ρ).MutuallySimulates (.returning x))
    (hb : ∃ y, (lower db γ ρ).MutuallySimulates (.returning y)) :
    (lower (.par da db) γ ρ).MutuallySimulates (lower (.pair da db) γ ρ) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact pure_pair hx hy

variable {e p : LetParIter.Tm ν Instr n} {l r : LetParIter.Tm ν Instr (n + 1)}

private theorem lower_parallel_eq {a b : LetParIter.Tm ν Instr n}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    lower (.par da db) γ ρ = (lower da γ ρ).parallel (lower db γ ρ) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lower_case_eq (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    lower (.case (h := LetParIter.hasCase) de dl dr) γ ρ =
      (lower de γ ρ).bind (Sum.elim (fun a => lower dl γ (ρ, a)) (fun b => lower dr γ (ρ, b))) := by
  rw [lower]
  congr 1
  funext s
  cases s <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem lower_parCaseLeft_of (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (he : ∃ s, (lower de γ ρ).MutuallySimulates (.returning s)) :
    (lower (.par (.case (h := LetParIter.hasCase) de dl dr) dp) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par dl (LetParIter.Typing.lift dp))
        (.par dr (LetParIter.Typing.lift dp))) γ ρ) := by
  let branch := Sum.elim (fun a => lower dl γ (ρ, a)) (fun b => lower dr γ (ρ, b))
  have expanded :
      Sum.elim (fun a => (lower dl γ (ρ, a)).parallel (lower dp γ ρ))
          (fun b => (lower dr γ (ρ, b)).parallel (lower dp γ ρ)) =
        fun s => (branch s).parallel (lower dp γ ρ) := by
    funext s
    cases s <;> rfl
  simp only [lower_case_eq, lower_parallel_eq, lower_lift]
  obtain ⟨s, hs⟩ := he
  exact (congrArg (fun next =>
    (((lower de γ ρ).bind branch).parallel (lower dp γ ρ)).MutuallySimulates
      ((lower de γ ρ).bind next)) expanded).mpr (par_case_left branch (lower dp γ ρ) hs)

set_option backward.isDefEq.respectTransparency false in
theorem lower_parCaseRight_of (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (he : ∃ s, (lower de γ ρ).MutuallySimulates (.returning s)) :
    (lower (.par dp (.case (h := LetParIter.hasCase) de dl dr)) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par (LetParIter.Typing.lift dp) dl)
        (.par (LetParIter.Typing.lift dp) dr)) γ ρ) := by
  let branch := Sum.elim (fun a => lower dl γ (ρ, a)) (fun b => lower dr γ (ρ, b))
  have expanded :
      Sum.elim (fun a => (lower dp γ ρ).parallel (lower dl γ (ρ, a)))
          (fun b => (lower dp γ ρ).parallel (lower dr γ (ρ, b))) =
        fun s => (lower dp γ ρ).parallel (branch s) := by
    funext s
    cases s <;> rfl
  simp only [lower_case_eq, lower_parallel_eq, lower_lift]
  obtain ⟨s, hs⟩ := he
  exact (congrArg (fun next =>
    ((lower dp γ ρ).parallel ((lower de γ ρ).bind branch)).MutuallySimulates
      ((lower de γ ρ).bind next)) expanded).mpr (par_case_right branch (lower dp γ ρ) hs)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure
