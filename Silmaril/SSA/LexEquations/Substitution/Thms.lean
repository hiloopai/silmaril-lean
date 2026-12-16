module

public import Silmaril.SSA.LexEquations.Substitution.Defs
import Silmaril.Proofs.SSA.LexEquations.Substitution

/-! # Annotated substitution and pointwise rewriting for lexical SSA -/

public section

namespace SSA.LexEquations

variable {S : Sig} {Γ Δ Θ L K : Ctx S} {A B : S.Ty} {ε e : Eff} {F : Fragment}
  {γ : Bounds Γ} {δ : Bounds Δ} {σ θ : Images γ Δ}

/-- Every port term is well typed in its original all-value context. -/
theorem Scoped.values (a : Tm S ε Γ A) : Scoped (Bounds.values Γ) a :=
  Proofs.scoped_values a

/-- Every port region is well typed in its original all-value context. -/
theorem ScopedRegion.values (r : Rgn S Γ L) : ScopedRegion (Bounds.values Γ) r :=
  Proofs.region_values r

/-- Renaming into slots with the same bounds preserves typing. -/
theorem Scoped.ren {a : Tm S ε Γ A} (ha : Scoped γ a) (ρ : Ren Γ Δ)
    (h : ∀ ⦃B : S.Ty⦄ (x : Var Γ B), δ (ρ x) = γ x) : Scoped δ (a.ren ρ) :=
  Proofs.scoped_ren ha ρ h

/-- A substitution remains typed beneath a binder. -/
theorem Images.Typed.lift (h : σ.Typed δ) : (σ.lift (A := A)).Typed δ.lift :=
  Proofs.lift_typed h

/-- Lemma 3.2 for terms. The result type and effect are unchanged. -/
theorem Images.Typed.term (h : σ.Typed δ) (a : Tm S ε Γ A) (ha : Scoped γ a) :
    Scoped δ (σ.term a ha) :=
  Proofs.term_typed h a ha

/-- Lemma 3.2 for regions, including recursive block parameters. -/
theorem Images.Typed.region (h : σ.Typed δ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    ScopedRegion δ (σ.region r hr) :=
  Proofs.region_typed h r hr

/-- On pure images substitution agrees with the port, even at impure slots. -/
theorem Images.term_ofSubst (τ : Subst Γ Δ) (a : Tm S ε Γ A) (h : Scoped γ a) :
    (Images.ofSubst γ τ).term a h = a.subst τ :=
  Proofs.term_ofSubst τ a h

/-- On pure images the region operation coincides with value substitution. -/
theorem Images.region_ofSubst (τ : Subst Γ Δ) (r : Rgn S Γ L) (h : ScopedRegion γ r) :
    (Images.ofSubst γ τ).region r h = r.subst τ :=
  Proofs.region_ofSubst τ r h

/-- The bound on syntax is independent of subsumption. -/
theorem Fragment.fits_widen (F : Fragment) (a : Tm S ε Γ A) : F.fits (widen a) ↔ F.fits a :=
  Proofs.fits_widen F a

/-- Pointwise equality survives lifting the two substitutions. -/
theorem Images.Agree.lift (h : Images.Agree F σ θ) : Images.Agree F (σ.lift (A := A)) θ.lift :=
  Proofs.lift_agree h

/-- Rewrite each occurrence, retaining the derivation fragment. -/
theorem Images.Agree.term (h : Images.Agree F σ θ) (a : Tm S ε Γ A) (ha : Scoped γ a)
    (hf : F.fits a) : ExprEq F (widen (σ.term a ha)) (widen (θ.term a ha)) :=
  Proofs.term_congr h a ha hf

/-- Rewrite within a paper region using paper expression proofs. -/
theorem Images.Agree.region (h : Images.Agree .paper σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r)
    (hf : IsPaper r) : RegionEq (σ.region r hr) (θ.region r hr) :=
  Proofs.region_congr h r hr hf

/-- Pointwise λ_iter equality gives inherited equality for all regions. -/
theorem Images.Agree.region_iter (h : Images.Agree .iter σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    Rgn.Eqv (σ.region r hr) (θ.region r hr) :=
  Proofs.region_iter_congr h r hr

/-- Lemma 3.2 for simultaneous substitutions. -/
theorem Images.Typed.comp {η : Bounds Θ} {τ : Images δ Θ} (h : σ.Typed δ) (k : τ.Typed η) :
    (σ.comp τ h).Typed η :=
  fun _ x => k.term (σ x) (h x)

/-- Lemma 3.2 for a label substitution, under each label parameter. -/
theorem Images.Typed.labels (h : σ.Typed δ) (τ : Rgn.LSubst S Γ L K)
    (ht : ∀ ⦃B : S.Ty⦄ (x : Var L B), ScopedRegion γ.lift (τ x)) (x : Var L A) :
    ScopedRegion δ.lift (σ.labels τ ht x) :=
  h.lift.region (τ x) (ht x)

/-- Rewrite the images of another substitution. -/
theorem Images.Agree.comp {η : Bounds Θ} (h : Images.Agree F σ θ) (τ : Images η Γ)
    (ht : τ.Typed γ) (hf : ∀ ⦃B : S.Ty⦄ (x : Var Θ B), F.fits (τ x)) :
    Images.Agree F (τ.comp σ ht) (τ.comp θ ht) :=
  fun _ x => h.term (τ x) (ht x) (hf x)

/-- Rewrite under each parameter of a paper label substitution. -/
theorem Images.Agree.labels (h : Images.Agree .paper σ θ) (τ : Rgn.LSubst S Γ L K)
    (ht : ∀ ⦃B : S.Ty⦄ (x : Var L B), ScopedRegion γ.lift (τ x))
    (hf : ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (τ x)) (x : Var L A) :
    RegionEq (σ.labels τ ht x) (θ.labels τ ht x) :=
  h.lift.region (τ x) (ht x) (hf x)

end SSA.LexEquations
