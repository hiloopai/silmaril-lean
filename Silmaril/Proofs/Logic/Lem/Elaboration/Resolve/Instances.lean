module

public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Classes.Link.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs.Instances
open Core Directives.Inline
variable {F : Fragment} {n m d : Nat}

private theorem cast_forget {Γ : Ctx m d} {a b : Ty m} (eq : a = b) (t : Term F Γ a) :
    Inference.forget (eq ▸ t : Term F Γ b).erase = Inference.forget t.erase := by cases eq; rfl

theorem forget_instance (σ : Fin n → Ty m) {Γ : Ctx n d} {Δ : Ctx m d} (h : InstCtx σ Γ Δ)
    {a : Ty n} (t : Term F Γ a) :
    Inference.forget (instantiate σ h t).erase = Inference.forget t.erase := by
  induction t with
  | var i => rw [instantiate, cast_forget]; rfl
  | bool _ => rfl
  | global r => rw [instantiate]; unfold Ref.term; erw [cast_forget]; rfl
  | lam t ih => simp only [instantiate, Term.erase, Inference.forget, ih]
  | app t u it iu => exact congrArg₂ Inference.Expr.app (it h) (iu h)

private theorem inst_ne {Γ : Ctx n d} {Δ Ω : Ctx m d}
    {σ τ : Fin n → Ty m} (diff : ∀ i, σ i ≠ τ i)
    (h : InstCtx σ Γ Δ) (k : InstCtx τ Γ Ω) {a : Ty n} (t : Term F Γ a)
    (bound : QuantifiedProjection.binds t.erase) :
    (instantiate σ h t).erase ≠ (instantiate τ k t).erase := by
  induction t with
  | var _ | bool _ | global _ => cases bound
  | @lam d Γ a b t ih =>
    intro eq
    obtain ⟨eq, rest⟩ := Linked.lam.inj eq
    cases a with
    | param i => exact diff i eq
    | _ => exact ih _ _ bound rest
  | app f x ih ik =>
    intro eq
    obtain ⟨fn, arg⟩ := Linked.app.inj eq
    rcases Bool.or_eq_true_iff.mp bound with bf | bx
    · exact ih h k bf fn
    · exact ik h k bx arg

theorem erased_ambiguous (b : Term F (Fin.elim0 : Ctx n 0) .bool)
    (bound : QuantifiedProjection.binds b.erase) :
    ¬ Inference.Unambiguous (n := m) Fin.elim0 (Inference.forget b.erase) .bool := by
  intro unique
  let σ : Fin n → Ty m := fun _ => .bool
  let τ : Fin n → Ty m := fun _ => .nat
  have hσ : InstCtx σ Fin.elim0 Fin.elim0 := fun i => i.elim0
  have hτ : InstCtx τ Fin.elim0 Fin.elim0 := fun i => i.elim0
  have same := unique _ _ (forget_instance σ hσ b) (forget_instance τ hτ b)
  exact inst_ne (by intro i e; cases e) hσ hτ b bound (congrArg Term.erase same)

variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {s : Scheme} {b : Body w.frag s}

theorem check_instance (p : Principal w ns e s b) {u} (r : Resolved w ns [] e u)
    (σ : Fin s.arity → Ty m) :
    Inference.check Fin.elim0 u (s.body.subst σ) = some (instantiate σ (fun i => i.elim0) b) := by
  rw [r.unique p.1, Inference.check_eq_some_iff, forget_instance]
  exact ⟨rfl, (p.2 _ _).2⟩

theorem instance_value (p : Principal w ns e s b)
    (σ : Fin s.arity → Ty m) (t : Term w.frag Fin.elim0 (s.body.subst σ))
    (r : Resolved w ns [] e (Inference.forget t.erase)) (D : TypeModel) (M : @Model D w.frag) (δ : TyEnv m) :
    letI := D
    HEq (t.value M δ) (b.value M fun i => (σ i).denote δ) := by
  let _ := D
  let spec : Term w.frag Fin.elim0 (s.body.subst σ) := instantiate σ (fun i => i.elim0) b
  have eq : t = spec := (p.2 _ _).2 t spec (r.unique p.1) (forget_instance σ _ b)
  rw [eq]
  exact eval_instantiate _ _ _ _ _ _ _ fun i => i.elim0

variable {names : Classes.Link.Globals w.frag} {src : Body (Classes.source w.frag) s}

theorem qualified_check (h : Principal (Classes.Link.view w names) ns e s src)
    {u : Inference.Expr (Classes.source w.frag) 0}
    (r : Resolved (Classes.Link.view w names) ns [] e u)
    (σ : Fin s.arity → Ty m) (needs : List (Classes.Requirement m)) (B : Classes.Backend w.frag) :
    let q := Classes.Qualified.mk ⟨m, s.body.subst σ⟩ needs
    B.check q u = B.close q (instantiate σ (fun i => i.elim0) src) := by
  let q := Classes.Qualified.mk ⟨m, s.body.subst σ⟩ needs
  exact congrArg (fun t : Option (Body (Classes.source w.frag) q.plain) => t.bind (B.close q)) (check_instance h r σ)

open Indreln.Binders in
theorem qualified_iff (p : Principal (Classes.Link.view w names) ns e s src)
    {u : Inference.Expr (Classes.source w.frag) 0}
    (r : Resolved (Classes.Link.view w names) ns [] e u)
    (σ : Fin s.arity → Ty m) (needs : List (Classes.Requirement m)) (B : Classes.Backend w.frag)
    (decided : B.Decided (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) src)) :
    let q := Classes.Qualified.mk ⟨m, s.body.subst σ⟩ needs
    ∀ out : Body w.frag q.lower, B.check q u = some out ↔
      q.Valid ∧ ∃ v : Term w.frag q.ctx q.plain.body,
        Classes.Translates B.data B.instances (outer Fin.elim0 (q.domains Ty.param))
          q.bindings (instantiate σ (fun i => i.elim0) src) v ∧
        Classes.abstractArgs (q.domains Ty.param) v = out := by
  intro q out
  have eq := qualified_check p r σ needs B
  change B.check q u = B.close q _ at eq
  rw [eq, Classes.Backend.close]
  by_cases hv : q.Valid
  · simp only [hv, ite_true, Classes.Backend.body, true_and]
    erw [Option.map_eq_some_iff]
    exact exists_congr fun _ => and_congr_left fun _ => B.translate_iff decided
  · simp [hv]

end Silmaril.Logic.Lem.Elaboration.Proofs.Instances
