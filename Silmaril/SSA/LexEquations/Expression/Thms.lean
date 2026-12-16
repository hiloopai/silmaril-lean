module

public import Silmaril.SSA.LexEquations.Expression.Defs
import Silmaril.Proofs.SSA.LexEquations.Expression

/-! # Neel Krishnaswami's (E3) for expressions and the iteration extension -/

public section

namespace SSA.LexEquations

open Tm

variable {S : Sig} {Γ Δ : Ctx S} {A B : S.Ty} {F : Fragment}
  {a b : Tm S .imp Γ A}

/-- λ_iter accepts every well-typed term. -/
theorem Fragment.fits_iter {ε : Eff} (a : Tm S ε Γ A) : Fragment.iter.fits a :=
  Proofs.fits_iter a

/-- Pure terms are available at all three bounds. -/
theorem Fragment.fits_up {ε : Eff} (F : Fragment) (v : Tm S .pure Γ A) : F.fits (v.up (ε := ε)) :=
  Proofs.fits_up F v

/-- Renaming preserves and reflects the syntax restriction. -/
theorem Fragment.fits_ren {ε : Eff} (F : Fragment) (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    F.fits (a.ren ρ) ↔ F.fits a :=
  Proofs.fits_ren F a ρ

/-- Inserting pure terms preserves and reflects the syntax restriction. -/
theorem Fragment.fits_subst {ε : Eff} (F : Fragment) (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    F.fits (a.subst σ) ↔ F.fits a :=
  Proofs.fits_subst F a σ

/-- Pure syntax is iteration-free. -/
theorem Fragment.value_fits {ε : Eff} (a : Tm S ε Γ A) (ha : Fragment.value.fits a) :
    Fragment.paper.fits a :=
  Proofs.value_fits a ha

/-- The restriction holds at every node of a derivation. -/
theorem ExprEq.endpoints (h : ExprEq F a b) : F.fits a ∧ F.fits b :=
  Proofs.endpoints h

/-- Pure derivations are valid at the paper's upper effect bound. -/
theorem ExprEq.weaken (h : ExprEq .value a b) : ExprEq .paper a b :=
  Proofs.value_paper h

/-- Initial-expr, derived using a pure empty term instead of an empty variable. -/
theorem ExprEq.initial_of_pure (v : Tm S .pure Γ .zero) (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b :=
  Proofs.initial_of_pure v ha hb

/-- Expose evaluation of the argument to a pure instruction. -/
theorem ExprEq.pop_bind (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) (ha : F.fits a) :
    ExprEq F (pop p a) (let_ a (pop p (var .z))) :=
  Proofs.pop_bind p a ha

/-- Expose evaluation of the argument to an effectful instruction. -/
theorem ExprEq.eop_bind (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (hf : F ≠ .value) (ha : F.fits a) :
    ExprEq F (eop f a) (let_ a (eop f (var .z))) :=
  Proofs.eop_bind f a hf ha

/-- Derived congruence for pure instructions. -/
theorem ExprEq.pop_congr (p : S.POp) {a b : Tm S .imp Γ (S.psrc p)} (h : ExprEq F a b) :
    ExprEq F (pop p a) (pop p b) :=
  Proofs.pop_congr p h

/-- Derived congruence for effectful instructions. -/
theorem ExprEq.eop_congr (f : S.EOp) {a b : Tm S .imp Γ (S.esrc f)} (hf : F ≠ .value)
    (h : ExprEq F a b) : ExprEq F (eop f a) (eop f b) :=
  Proofs.eop_congr f hf h

/-- Expose evaluation of the operand of abort. -/
theorem ExprEq.abort_bind (a : Tm S .imp Γ .zero) (ha : F.fits a) :
    ExprEq F (abort (A := A) a) (let_ a (abort (var .z))) :=
  Proofs.abort_bind a ha

/-- Bind the two components from left to right. -/
theorem ExprEq.pair_bind (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (ha : F.fits a) (hb : F.fits b) :
    ExprEq F (pair a b) (let_ a (let_ b.wk (pair (var (.s .z)) (var .z)))) :=
  Proofs.pair_bind a b ha hb

/-- Bind before injecting on the left. -/
theorem ExprEq.inl_bind (a : Tm S .imp Γ A) (ha : F.fits a) :
    ExprEq F (inl (B := B) a) (let_ a (inl (var .z))) :=
  Proofs.inl_bind a ha

/-- Bind before injecting on the right. -/
theorem ExprEq.inr_bind (b : Tm S .imp Γ B) (hb : F.fits b) :
    ExprEq F (inr (A := A) b) (let_ b (inr (var .z))) :=
  Proofs.inr_bind b hb

/-- A computation of empty type makes the continuation irrelevant. -/
theorem ExprEq.init (a : Tm S .imp Γ .zero) (b c : Tm S .imp (A :: Γ) B)
    (ha : F.fits a) (hb : F.fits b) (hc : F.fits c) :
    ExprEq F (let_ (abort a) b) (let_ (abort a) c) :=
  Proofs.init a b c ha hb hc

/-- Substitution of values preserves derivations at the original bound. -/
theorem ExprEq.subst (h : ExprEq F a b) (σ : Subst Γ Δ) : ExprEq F (a.subst σ) (b.subst σ) :=
  Proofs.subst h σ

/-- Each intrinsic rule instance holds in λ_iter. -/
theorem ExprRule.sound (h : ExprRule a b) : Eqv a b :=
  Proofs.rule_sound h

/-- (E3) for expressions, at either paper bound or with iteration. -/
theorem ExprEq.sound (h : ExprEq F a b) : Eqv a b :=
  Proofs.expr_sound h

/-- Rebuild a λ_iter derivation using Figures 14–16 extended by iteration. -/
theorem ExprEq.of_iter (h : Eqv a b) : ExprEq .iter a b :=
  Proofs.expr_complete h

/-- Capture-avoiding renaming preserves the bound of a proof. -/
theorem ExprEq.ren (h : ExprEq F a b) (ρ : Ren Γ Δ) :
    ExprEq F (a.ren ρ) (b.ren ρ) := by
  simpa only [Tm.subst_ofRen] using h.subst (Subst.ofRen ρ)

/-- Exact expression reflection with the six iteration rules enabled. -/
theorem ExprEq.iter_iff : ExprEq .iter a b ↔ Eqv a b :=
  ⟨ExprEq.sound, ExprEq.of_iter⟩

/-- Pure let β preserves the chosen bound on intermediate terms. -/
theorem ExprEq.beta (v : Tm S .pure Γ A) {a : Tm S .imp (A :: Γ) B} (ha : F.fits a) :
    ExprEq F (let_ v.up a) (a.subst₁ v) :=
  .step (.let_beta _ _) ⟨Fragment.fits_up _ v, ha⟩ ((Fragment.fits_subst _ _ _).2 ha)

end SSA.LexEquations
