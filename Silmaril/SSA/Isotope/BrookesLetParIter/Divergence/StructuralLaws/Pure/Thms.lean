module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Comparison
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Map
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms

/-! # Open machine comparisons for the pure parallel laws -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C D : SCType}

/-- The exact `LetParIter.Equiv.purePair` endpoints when both lowerings reduce
to immediate returns in the mutual simulation relation. -/
theorem lower_purePair_of {a b : LetParIter.Tm ν Instr n}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (ha : ∃ x, (lower da γ ρ).MutuallySimulates (.returning x))
    (hb : ∃ y, (lower db γ ρ).MutuallySimulates (.returning y)) :
    (lower (.par da db) γ ρ).MutuallySimulates (lower (.pair da db) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.lower_purePair_of
    da db γ ρ ha hb

/-- The exact `LetParIter.Equiv.map` endpoints when both result continuations
compare with immediate returns at each input. -/
theorem lower_map_of {a b : LetParIter.Tm ν Instr n} {f g : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (df : Parallel.Derivation Instr Γ (.snoc β A) f C)
    (dg : Parallel.Derivation Instr Γ (.snoc β B) g D) (γ : CtxDen Γ) (ρ : BoundDen β)
    (hf : ∀ x : value A, ∃ y, (lower df γ (ρ, x)).MutuallySimulates (.returning y))
    (hg : ∀ x : value B, ∃ y, (lower dg γ (ρ, x)).MutuallySimulates (.returning y)) :
    (lower (.par (.let₁ da df) (.let₁ db dg)) γ ρ).MutuallySimulates
      (lower (.let₂ (.par da db) (.pair (LetParIter.Typing.leftResult df)
        (LetParIter.Typing.underBinder dg))) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.lower_map_of
    da db df dg γ ρ hf hg

variable {e p : LetParIter.Tm ν Instr n} {l r : LetParIter.Tm ν Instr (n + 1)}

/-- The exact `LetParIter.Equiv.parCaseLeft` endpoints when the canonical
scrutinee compares with an immediate return. -/
theorem lower_parCaseLeft_of (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (he : ∃ s, (lower de γ ρ).MutuallySimulates (.returning s)) :
    (lower (.par (.case (h := LetParIter.hasCase) de dl dr) dp) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par dl (LetParIter.Typing.lift dp))
        (.par dr (LetParIter.Typing.lift dp))) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.lower_parCaseLeft_of
    de dl dr dp γ ρ he

/-- The exact `LetParIter.Equiv.parCaseRight` endpoints when the canonical
scrutinee compares with an immediate return. -/
theorem lower_parCaseRight_of (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (he : ∃ s, (lower de γ ρ).MutuallySimulates (.returning s)) :
    (lower (.par dp (.case (h := LetParIter.hasCase) de dl dr)) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par (LetParIter.Typing.lift dp) dl)
        (.par (LetParIter.Typing.lift dp) dr)) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.lower_parCaseRight_of
    de dl dr dp γ ρ he

private theorem pure_returns {t : LetParIter.Tm ν Instr n}
    (d : Parallel.Derivation Instr Γ β t A) (hp : Parallel.Pure (⊥ : Bool) t)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    ∃ x, (lower d γ ρ).MutuallySimulates (.returning x) := by
  obtain ⟨x, _, h⟩ := lower_pure d hp γ ρ
  exact ⟨x, h.mutuallySimulates_returning⟩

/-- Canonical machine comparison for `LetParIter.Equiv.purePair` in SC. -/
theorem lower_purePair {a b : LetParIter.Tm ν Instr n}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (ha : Parallel.Pure (⊥ : Bool) a) (hb : Parallel.Pure (⊥ : Bool) b)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.par da db) γ ρ).MutuallySimulates (lower (.pair da db) γ ρ) :=
  lower_purePair_of da db γ ρ (pure_returns da ha γ ρ) (pure_returns db hb γ ρ)

/-- Canonical machine comparison for `LetParIter.Equiv.map` in SC. -/
theorem lower_map {a b : LetParIter.Tm ν Instr n} {f g : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (df : Parallel.Derivation Instr Γ (.snoc β A) f C)
    (dg : Parallel.Derivation Instr Γ (.snoc β B) g D)
    (hf : Parallel.Pure (⊥ : Bool) f) (hg : Parallel.Pure (⊥ : Bool) g)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.par (.let₁ da df) (.let₁ db dg)) γ ρ).MutuallySimulates
      (lower (.let₂ (.par da db) (.pair (LetParIter.Typing.leftResult df)
        (LetParIter.Typing.underBinder dg))) γ ρ) :=
  lower_map_of da db df dg γ ρ
    (fun x => pure_returns df hf γ (ρ, x)) (fun y => pure_returns dg hg γ (ρ, y))

/-- Canonical machine comparison for `LetParIter.Equiv.parCaseLeft` in SC. -/
theorem lower_parCaseLeft (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (he : Parallel.Pure (⊥ : Bool) e) (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.par (.case (h := LetParIter.hasCase) de dl dr) dp) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par dl (LetParIter.Typing.lift dp))
        (.par dr (LetParIter.Typing.lift dp))) γ ρ) :=
  lower_parCaseLeft_of de dl dr dp γ ρ (pure_returns de he γ ρ)

/-- Canonical machine comparison for `LetParIter.Equiv.parCaseRight` in SC. -/
theorem lower_parCaseRight (de : Parallel.Derivation Instr Γ β e (coprod A B))
    (he : Parallel.Pure (⊥ : Bool) e) (dl : Parallel.Derivation Instr Γ (.snoc β A) l C)
    (dr : Parallel.Derivation Instr Γ (.snoc β B) r C) (dp : Parallel.Derivation Instr Γ β p D)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.par dp (.case (h := LetParIter.hasCase) de dl dr)) γ ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) de (.par (LetParIter.Typing.lift dp) dl)
        (.par (LetParIter.Typing.lift dp) dr)) γ ρ) :=
  lower_parCaseRight_of de dl dr dp γ ρ (pure_returns de he γ ρ)

end Silmaril.Isotope.BrookesLetParIter.Divergence
