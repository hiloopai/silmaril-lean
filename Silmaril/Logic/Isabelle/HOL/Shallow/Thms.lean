module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Defs
import Silmaril.Proofs.Logic.Isabelle.HOL.Shallow.Closure

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Shallow

open HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {S : HolSig} {Γ : List Ty} (M : Model.{u} S.sig)

theorem close_wf {p : Pure.Formula} (hg : ∀ A ∈ Γ, A.WellFormed S.sig.tyOps)
    (hp : p.WellFormed S Γ) : (close Γ p).WellFormed S [] :=
  Proofs.close_wf hg hp

theorem holds_close (N : Pure.Model.{u} S) (ρ : TypeValuation.{u}) (ν : FreeEnv N.object ρ)
    (π : Nat → Prop) (p : Pure.Formula) :
    Pure.Holds N ρ ν π BoundEnv.empty (close Γ p) ↔
      ∀ η : BoundEnv N.object ρ Γ, Pure.Holds N ρ ν π η p :=
  Proofs.holds_close N ρ ν π Γ p

/-- Validity quantifies over the environments of the entire judgment. -/
theorem Quote.valid_iff {p : Proposition.{u} S []} (q : Quote S [] p) :
    Pure.Valid (expand M) q.sentence ↔ ∀ ρ ν π, p M ρ ν π BoundEnv.empty :=
  forall_congr' fun ρ => forall_congr' fun ν => forall_congr' fun π =>
    q.holds M ρ ν π BoundEnv.empty

/-- A derivation in the presented fragment yields the shallow conclusion
at any point satisfying the local hypotheses. -/
theorem Quote.sound {p : Proposition.{u} S Γ} (q : Quote S Γ p) {H : List Pure.Formula}
    (d : Pure.Derives (axioms.obj S) Γ H q.formula) (ρ : TypeValuation.{u})
    (ν : FreeEnv M ρ) (π : Nat → Prop) (η : BoundEnv M ρ Γ)
    (hH : ∀ f ∈ H, Pure.Holds (expand M) ρ ν π η f) : p M ρ ν π η :=
  (q.holds M ρ ν π η).mp (d.sound (expand M) (expand_models M) ρ ν π η hH)

end Silmaril.Logic.Isabelle.HOL.Shallow
