module

public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs

/-! # Structural proofs for the abort-sequencing extension -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.AbortEquiv

universe u v w r

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ν : Type w} [DecidableEq ν] {ε : Type r} [HasEff Φ ε]
  {pe : ε} {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}

theorem symm_proof (h : AbortEquiv pe Γ β a b A) : AbortEquiv pe Γ β b a A := by
  induction h with
  | equiv h => exact .equiv h.symm
  | primitive law ha hb =>
    cases law with
    | sequence hs => exact .primitive (.unsequence hs) hb ha
    | unsequence hs => exact .primitive (.sequence hs) hb ha
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | op _ ih => exact .op ih
  | let₁ _ _ ih₁ ih₂ => exact .let₁ ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | let₂ _ _ ih₁ ih₂ => exact .let₂ ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ih₁ ih₂ ih₃ => exact .case ih₁ ih₂ ih₃
  | abort _ ih => exact .abort ih
  | iter _ _ ih₁ ih₂ => exact .iter ih₁ ih₂

theorem toEquiv_of_sequence_proof
    (sequence : ∀ {m : Nat} {δ : BoundCtx τ m} {t : Tm ν Φ m} {B : τ},
      HasType Φ Γ δ t Silmaril.empty → Equiv pe Γ δ (.abort t) (.let₁ t (.abort (.bv 0))) B)
    (h : AbortEquiv pe Γ β a b A) : Equiv pe Γ β a b A := by
  refine Refinement.least ?_ h
  exact {
    equiv := id
    primitive := fun law _ _ => by
      cases law with
      | sequence ht => exact sequence ht
      | unsequence ht => exact (sequence ht).symm
    trans := .trans
    op := .op
    let₁ := .let₁
    pair := .pair
    let₂ := .let₂
    inl := .inl
    inr := .inr
    case := .case
    abort := .abort
    iter := .iter }

end Silmaril.Isotope.LetIter.LocallyNameless.AbortEquiv
