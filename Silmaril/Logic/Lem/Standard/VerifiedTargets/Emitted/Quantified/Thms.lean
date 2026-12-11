module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Read
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified

/-! # Satisfaction depends only on observed operations under their actual binders -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
open Core
variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {D : TypeModel}

theorem eval_eq {a : Ty n} (M K : Model F) (δ : TyEnv n) (t : Term F Γ a)
    (same : Same M K δ t) (ρ : Env δ Γ) : t.eval M δ ρ = t.eval K δ ρ :=
  Proofs.eval_eq M K δ t same ρ

theorem Law.eval_iff (L : Operators F) (M : Model F) (δ : TyEnv n) (p : Law F Γ)
    (ok : p.logical L M δ) (ρ : Env δ Γ) :
    (p.term L).eval M δ ρ = true ↔ p.holds M δ ρ :=
  Proofs.eval_iff L M δ p ok ρ

theorem Law.transfer (L : Operators F) (M K : Model F) (δ : TyEnv n) (p : Law F Γ)
    (same : Same K M δ (p.term L)) (ok : p.logical L M δ) (ρ : Env δ Γ) :
    (p.term L).eval K δ ρ = true ↔ p.holds M δ ρ := by
  rw [eval_eq K M δ _ same, p.eval_iff L M δ ok]

variable {key : Ref F n → Elaboration.Key} {rs ds xs} {p : Proposition F n}

/-- Every field, binder and specialization, including repeated uses. -/
theorem read_exact (h : read? key rs ds xs = some p) :
    encode key p.erase = xs ∧ Lem.ToHOL.refs p = rs ∧ Lem.ToHOL.domains p = ds :=
  ⟨((read_iff ..).mp h).2, Proofs.occurrences ((read_iff ..).mp h).1⟩

open Lem.ToHOL in
/-- Transfer the decoded occurrence slots to a larger signature with
the same type layout. The equality is at the given type assignment. -/
theorem read_reduct {G} {l : Layout n} (h : read? key rs ds xs = some p)
    (b : Binding G l) (f : Hom F G) (types : (layout p).types = l.types)
    (slots : ((binding p).map f).refs <+: b.refs) (inc : (layout p).sign ≤ l.sign)
    (M : Model F) (N : Model G) (δ : TyEnv n)
    (ok : ∀ r ∈ rs, (r.map f).eval N δ = r.eval M δ) :
    Institution.Metatheory.HOL.Model.reduct inc (b.model N δ) = (binding p).model M δ :=
  (binding p).model_reduct b f types slots inc M N δ (fun r hr => ok r ((read_exact h).2.1 ▸ hr))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
