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

/-- Composing type arguments preserves the resolved untyped tree, including global identities. -/
theorem forget_instance (σ : Fin n → Ty m) {Γ : Ctx n d} {Δ : Ctx m d} (h : InstCtx σ Γ Δ)
    {a : Ty n} (t : Term F Γ a) :
    Inference.forget (instantiate σ h t).erase = Inference.forget t.erase :=
  Proofs.Instances.forget_instance σ h t

variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {s : Scheme} {b : Body w.frag s}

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
