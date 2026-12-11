module

public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Classes.Link.Thms

import Silmaril.Proofs.Logic.Lem.Elaboration.Resolve.Instances

/-! # Checking and interpreting specializations of resolved Lem source -/

public section
namespace Silmaril.Logic.Lem.Elaboration
open Core Directives.Inline
variable {F : Fragment} {n m d : Nat}

/-- Every instance whose domain is the checked ground input factors
uniquely through the retained parameters, and conversely. This
classifies the full vector of type arguments, including phantom slots. -/
theorem Forwards.instances {a : Ty n} {u : Ty 0} {args : Fin n → Ty m} (h : Forwards a u args)
    (σ : Fin n → Ty d) :
    a.subst σ = u.subst Fin.elim0 ↔
      ∃ τ : Fin m → Ty d, (∀ i, (args i).subst τ = σ i) ∧
        ∀ ρ, (∀ i, (args i).subst ρ = σ i) → ρ = τ :=
  Proofs.Instances.forwards h σ

/-- Composing type arguments preserves the resolved untyped tree, including global identities. -/
theorem forget_instance (σ : Fin n → Ty m) {Γ : Ctx n d} {Δ : Ctx m d} (h : InstCtx σ Γ Δ)
    {a : Ty n} (t : Term F Γ a) :
    Inference.forget (instantiate σ h t).erase = Inference.forget t.erase :=
  Proofs.Instances.forget_instance σ h t

/-- Two substitutions preserve the erased tree and the Boolean result
while changing an actual lambda domain. This applies in any new parameter scope. -/
theorem QuantifiedProjection.erased_ambiguous (b : Term F (Fin.elim0 : Ctx n 0) .bool)
    (bound : QuantifiedProjection.binds b.erase) :
    ¬ Inference.Unambiguous (n := m) Fin.elim0 (Inference.forget b.erase) .bool :=
  Proofs.Instances.erased_ambiguous b bound

theorem QuantifiedProjection.erased_rejected (b : Term F (Fin.elim0 : Ctx n 0) .bool)
    (bound : QuantifiedProjection.binds b.erase) :
    Inference.check (n := m) Fin.elim0 (Inference.forget b.erase) .bool = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun t h =>
    QuantifiedProjection.erased_ambiguous b bound ((Inference.check_eq_some_iff t).mp h).2

variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {s : Scheme} {b : Body w.frag s}

/-- Instantiation forwards every argument to the resolved symbol in
the original order. The values agree at every assignment in any model,
including interpretations that depend on hidden arguments. -/
theorem SchemeAlias.spec (h : SchemeAlias w ns e s b.erase) :
    ∃ (p : Surface.Path) (k : Key) (c : w.frag.Const s), e = .ident p ∧
      ns.Resolves (components p) k ∧ w.lookup k = some ⟨s, c⟩ ∧
      (∀ {m : Nat} (σ : Fin s.arity → Ty m),
        (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) b).erase = .global ⟨s, c, σ⟩) ∧
      ∀ (D : TypeModel) (M : @Model D w.frag) δ, b.value M δ = M s c δ :=
  Proofs.Instances.alias_spec h

/-- An explicit identity instance does not license implicit use when
different substitutions give the same type. -/
theorem SchemeAlias.erased_rejected (h : SchemeAlias w ns e s b.erase)
    (σ τ : Fin s.arity → Ty m) (same : s.body.subst σ = s.body.subst τ) (diff : σ ≠ τ) :
    Inference.check Fin.elim0 (Inference.forget b.erase) (s.body.subst τ) = none :=
  Proofs.Instances.alias_erased_rejected h σ τ same diff

/-- At any substitution the checker recovers exactly the instantiated
body, for any resolution of the original expression. -/
theorem Principal.check_instance (p : Principal w ns e s b) {u} (r : Resolved w ns [] e u)
    (σ : Fin s.arity → Ty m) :
    Inference.check Fin.elim0 u (s.body.subst σ) = some (instantiate σ (fun i => i.elim0) b) :=
  Proofs.Instances.check_instance p r σ

/-- Every reconstruction at this instance agrees in every model,
including at nominal types. The carriers are related by type substitution. -/
theorem Principal.instance_value (p : Principal w ns e s b)
    (σ : Fin s.arity → Ty m) (t : Term w.frag Fin.elim0 (s.body.subst σ))
    (r : Resolved w ns [] e (Inference.forget t.erase)) (D : TypeModel) (M : @Model D w.frag) (δ : TyEnv m) :
    letI := D
    HEq (t.value M δ) (b.value M fun i => (σ i).denote δ) :=
  Proofs.Instances.instance_value p σ t r D M δ

variable {names : Classes.Link.Globals w.frag} {src : Body (Classes.source w.frag) s}

/-- Class checking at any chosen prefix is exactly dictionary insertion
into the specialized plain body. Both sides may fail. -/
theorem Principal.qualified_check (h : Principal (Classes.Link.view w names) ns e s src)
    {u : Inference.Expr (Classes.source w.frag) 0}
    (r : Resolved (Classes.Link.view w names) ns [] e u)
    (σ : Fin s.arity → Ty m) (needs : List (Classes.Requirement m)) (B : Classes.Backend w.frag) :
    let q := Classes.Qualified.mk ⟨m, s.body.subst σ⟩ needs
    B.check q u = B.close q (instantiate σ (fun i => i.elim0) src) :=
  Proofs.Instances.qualified_check h r σ needs B

open Indreln.Binders in
/-- If search decides the obligations in this one specialization,
success is equivalent to validity and a translation of this body under
the ordered table. Other specializations can choose different instances. -/
theorem Principal.qualified_iff (p : Principal (Classes.Link.view w names) ns e s src)
    {u : Inference.Expr (Classes.source w.frag) 0}
    (r : Resolved (Classes.Link.view w names) ns [] e u)
    (σ : Fin s.arity → Ty m) (needs : List (Classes.Requirement m)) (B : Classes.Backend w.frag)
    (decided : B.Decided (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) src)) :
    let q := Classes.Qualified.mk ⟨m, s.body.subst σ⟩ needs
    ∀ out : Body w.frag q.lower, B.check q u = some out ↔
      q.Valid ∧ ∃ v : Term w.frag q.ctx q.plain.body,
        Classes.Translates B.data B.instances (outer Fin.elim0 (q.domains Ty.param))
          q.bindings (instantiate σ (fun i => i.elim0) src) v ∧
        Classes.abstractArgs (q.domains Ty.param) v = out :=
  Proofs.Instances.qualified_iff p r σ needs B decided

end Silmaril.Logic.Lem.Elaboration
