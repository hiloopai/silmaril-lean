module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Instances.Thms
import Silmaril.Proofs.Logic.Lem.Elaboration.Resolve.Phantom

/-! # All instances of a closed Lem application with hidden global arguments -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Phantom
open Core Directives.Inline
variable {m : Nat} {w : World} {ns : Namespace} {e : Surface.ExprNode} {ps : List String}
  {a : Ty ps.length} {t : Term w.frag Fin.elim0 a}

/-- Every vector occurs, in order, at the hidden argument positions. -/
theorem Forwarded.arguments (h : Forwarded w ns e ps t.erase) (σ : Fin ps.length → Ty m) :
    slots (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) t).erase = List.ofFn σ :=
  Proofs.Phantom.forwarded h σ

/-- Exact classification for the ordinary resolved fragment, at any
result type and in any new type scope. Symbol identities are preserved. -/
theorem Forwarded.instances (h : Forwarded w ns e ps t.erase) {b : Ty m} (v : Term w.frag Fin.elim0 b) :
    Resolved w ns [] e (Inference.forget v.erase) ↔
      ∃! σ : Fin ps.length → Ty m, (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) t).erase = v.erase :=
  Proofs.Phantom.instances h v

/-- A different elaboration at the specified arguments agrees in every
model, even if the meanings of the globals depend on those arguments. -/
theorem Forwarded.instance_value (h : Forwarded w ns e ps t.erase)
    (σ : Fin ps.length → Ty m) (v : Term w.frag Fin.elim0 (a.subst σ))
    (r : Resolved w ns [] e (Inference.forget v.erase)) (args : slots v.erase = List.ofFn σ)
    (M : Interpretation w.frag) (δ : TyEnv m) :
    letI := M.types
    HEq (v.value M.terms δ) (t.value M.terms fun i => (σ i).denote δ) :=
  Proofs.Phantom.instance_value h σ v r args M δ

/-- The generalized sentence holds exactly when all typed ways of
resolving the source proposition hold. -/
theorem Forwarded.holds_iff {t : Term w.frag (n := ps.length) Fin.elim0 .bool}
    (h : Forwarded w ns e ps t.erase) (M : Interpretation w.frag) :
    t.close.holds M ↔ ∀ k (u : Term w.frag (n := k) Fin.elim0 .bool),
      Resolved w ns [] e (Inference.forget u.erase) → u.close.holds M :=
  Proofs.Phantom.holds_iff h M

/-- Check the actual lexical body before interpreting a linked obligation.
Later declarations affect the model through the restriction along the
recorded extension. No designated runtime or parametricity is required. -/
theorem claim_holds_iff {v : World} (q : Obligation v) {fuel hook}
    (ok : claim? fuel q.origin hook q.scope q.source = some q.body)
    (M : Interpretation v.frag) :
    q.sentence.holds M ↔ ∀ k (u : Term q.origin.frag (n := k) Fin.elim0 .bool),
      Resolved q.origin q.scope [] q.source.val (Inference.forget u.erase) →
        u.close.holds (M.reduct q.extension.hom) :=
  Proofs.Phantom.claim_holds_iff q ok M

end Silmaril.Logic.Lem.Elaboration.Phantom
