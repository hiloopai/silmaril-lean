module

public import Silmaril.SSA.LexEquations.Rewriting.Defs
import Silmaril.Proofs.SSA.LexEquations.Rewriting

/-! # Semantic rewriting of impure expressions in an indexed Elgot Freyd model -/

public section

namespace SSA.LexEquations

universe u v w

open CategoryTheory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {K : IndexedElgotFreyd.{w} V} {I : Interp S K}
  {Γ Δ Θ L N : Ctx S} {M : S.LTy} {A B : S.Ty} {ε e : Eff}
  {γ : Bounds Γ} {σ θ : Images γ Δ}

/-- Pointwise semantic equality persists under a fresh value parameter. -/
theorem Images.DenoteEq.lift (h : Images.DenoteEq I σ θ) :
    Images.DenoteEq I (σ.lift (A := A)) θ.lift :=
  Proofs.denote_lift h

/-- Theorem 5.9(a) at the specified interpretation. -/
theorem Images.DenoteEq.term (h : Images.DenoteEq I σ θ) (a : Tm S ε Γ A) (ha : Scoped γ a) :
    I.interp (σ.term a ha) = I.interp (θ.term a ha) :=
  Proofs.denote_term h a ha

/-- Theorem 5.9(c) for the inherited semantics, including where-blocks. -/
theorem Images.DenoteEq.region (h : Images.DenoteEq I σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    I.interpL (σ.region r hr).tr = I.interpL (θ.region r hr).tr :=
  Proofs.denote_region h r hr

/-- Theorem 5.9(d) for the entire translated label record. -/
theorem Images.DenoteEq.labels (h : Images.DenoteEq I σ θ) (τ : Rgn.LSubst S Γ L N)
    (ht : ∀ ⦃B : S.Ty⦄ (x : Var L B), ScopedRegion γ.lift (τ x)) :
    I.interpL (σ.labels τ ht).tr = I.interpL (θ.labels τ ht).tr :=
  Proofs.denote_labels h τ ht

/-- Pointwise equality gives equality of the ordered context products. -/
theorem Images.DenoteEq.denote (h : Images.DenoteEq I σ θ) : σ.denote I = θ.denote I :=
  Proofs.denote_images h

/-- Theorem 5.9(b), evaluating the images of a substituted substitution in order. -/
theorem Images.DenoteEq.comp {η : Bounds Θ} (h : Images.DenoteEq I σ θ) (τ : Images η Γ)
    (ht : τ.Typed γ) : (τ.comp σ ht).denote I = (τ.comp θ ht).denote I :=
  Images.DenoteEq.denote (fun _ x => h.term (τ x) (ht x))

end SSA.LexEquations
