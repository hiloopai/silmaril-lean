module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Defs

/-! # Remaining generator obligations for canonical Brookes weak simulation -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization

open Parallel LetIter.ProofRelevant.Semantics LetParIter
open GeneratedSoundness (Related)

variable {ν : Type} [DecidableEq ν]

set_option backward.isDefEq.respectTransparency false in
/-- The exact local obligations left after applying the contextual, structural,
renaming, let-beta, and iteration results to the generated-equivalence dispatcher. -/
structure Remainder (Γ : Ctx ν SCType) : Prop where
  native {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {a b : LetIter.LocallyNameless.Tm ν Instr n}
      (da : LetIter.LocallyNameless.Derivation Instr Γ β a A)
      (db : LetIter.LocallyNameless.Derivation Instr Γ β b A) :
      LetIter.ProofRelevant.LocallyNameless.TypedEquiv.Related (⊥ : Bool) Γ
        (nativeTyping da) (nativeTyping db) →
      Related Lowered.MutuallySimulates γ ρ (derivation da) (derivation db)
  bsubst {n k : Nat} {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ}
      {σ : Fin n → LetParIter.Tm ν Instr k} (s : Subst (Γ := Γ) β δ σ)
      (hs : ∀ i, Pure (⊥ : Bool) (σ i)) (da : Derivation Instr Γ β a A)
      (db : Derivation Instr Γ β b A) {η : BoundDen δ} :
      (∀ ξ : BoundDen β, Related Lowered.MutuallySimulates γ ξ da db) →
      Related Lowered.MutuallySimulates γ η (Typing.bsubst s da) (Typing.bsubst s db)
  iterUniformity {n : Nat} {β : BoundCtx SCType n} {A A' B : SCType}
      {a : LetParIter.Tm ν Instr n}
      {h f f' : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A)
      (dh : Derivation Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
      (df : Derivation Instr Γ (.snoc β A) f (coprod B A))
      (df' : Derivation Instr Γ (.snoc β A') f' (coprod B A')) :
      (∀ x : value A, Related (β := .snoc β A) Lowered.MutuallySimulates γ (ρ, x)
        (Typing.uniformityLeft df dh) (Typing.uniformityRight df' dh)) →
      Related Lowered.MutuallySimulates γ ρ (.iter (h := rfl) da df)
        (.iter (h := rfl) (.let₁ da dh) df')

end Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization
