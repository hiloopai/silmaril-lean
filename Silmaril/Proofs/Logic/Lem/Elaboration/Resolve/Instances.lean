module

public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Classes.Link.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs.Instances
open Core Directives.Inline
variable {F : Fragment} {n m d : Nat}

private theorem used_eq {a : Ty n} {σ τ : Fin n → Ty d} (eq : a.subst σ = a.subst τ)
    (i : Fin n) (used : i ∉ remaining a) : σ i = τ i := by
  let lift := fun (ρ : Fin n → Ty d) (x : Nat) => if h : x < n then ρ ⟨x,h⟩ else .bool
  let p := Inference.instantiate (n := 0) ⟨n,a⟩ 0
  have inst (ρ : Fin n → Ty d) : Inference.Pattern.decode Fin.elim0 (lift ρ) p = a.subst ρ := by
    rw [show p = Inference.instantiate _ _ from rfl, Inference.decode_instantiate]
    simp [lift]
  have mem : i.val ∈ p.vars := by simpa [remaining,p] using used
  have h := (Inference.Pattern.decode_eq_iff p Fin.elim0 _ _).mp
    ((inst σ).trans (eq.trans (inst τ).symm)) i.val mem
  simpa [lift] using h

theorem forwards {a : Ty n} {u : Ty 0} {args : Fin n → Ty m} (h : Forwards a u args)
    (σ : Fin n → Ty d) :
    a.subst σ = u.subst Fin.elim0 ↔
      ∃ τ : Fin m → Ty d, (∀ i, (args i).subst τ = σ i) ∧
        ∀ ρ, (∀ i, (args i).subst ρ = σ i) → ρ = τ := by
  have domain (τ : Fin m → Ty d) : a.subst (fun i => (args i).subst τ) = u.subst Fin.elim0 := by
    rw [← Ty.subst_comp, h.domain_eq, Ty.subst_comp]
    exact congrArg u.subst (funext fun i => i.elim0)
  constructor
  · intro eq
    let τ := fun j : Fin m => σ ((remaining a).get (j.cast h.arity.symm))
    refine ⟨τ, ?_, ?_⟩
    · intro i
      by_cases absent : i ∈ remaining a
      · obtain ⟨j,rfl⟩ := List.get_of_mem absent
        rw [h.fresh, Ty.subst]
        rfl
      · exact used_eq ((domain τ).trans eq.symm) i absent
    · intro ρ all
      funext j
      have e := all ((remaining a).get (j.cast h.arity.symm))
      rw [h.fresh, Ty.subst] at e
      exact e
  · rintro ⟨τ,eq,_⟩
    rw [← funext eq]
    exact domain τ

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

private theorem erase_instRef {F n m} (σ : Fin n → Ty m) (r : Ref F n) {a : Ty n} (eq : r.type = a) :
    (instantiate (Γ := Fin.elim0) (Δ := Fin.elim0) σ (fun i => i.elim0) (r.term eq)).erase =
      .global (instRef σ r) := by
  cases eq
  exact Ref.erase_term ..

theorem alias_spec (h : SchemeAlias w ns e s b.erase) :
    ∃ (p : Surface.Path) (k : Key) (c : w.frag.Const s), e = .ident p ∧
      ns.Resolves (components p) k ∧ w.lookup k = some ⟨s, c⟩ ∧
      (∀ {m : Nat} (σ : Fin s.arity → Ty m),
        (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) b).erase = .global ⟨s, c, σ⟩) ∧
      ∀ (D : TypeModel) (M : @Model D w.frag) δ, b.value M δ = M s c δ := by
  obtain ⟨p, k, c, rfl, res, found, eq⟩ := h
  let r := Ref.mk s c Ty.param
  have ht := Term.erase_injective (eq.trans (r.erase_term s.body.subst_id).symm)
  refine ⟨p, k, c, rfl, res, found, ?_⟩
  rw [ht]
  exact ⟨fun σ => erase_instRef σ r s.body.subst_id,
    fun D M δ => eq_of_heq (r.eval_term s.body.subst_id M δ _)⟩

theorem alias_erased_rejected (h : SchemeAlias w ns e s b.erase)
    (σ τ : Fin s.arity → Ty m) (same : s.body.subst σ = s.body.subst τ) (diff : σ ≠ τ) :
    Inference.check Fin.elim0 (Inference.forget b.erase) (s.body.subst τ) = none := by
  obtain ⟨_, _, c, _, _, _, eq⟩ := h
  rw [eq]
  refine Option.eq_none_iff_forall_ne_some.mpr fun v hv => ?_
  let x := Ref.mk s c σ
  let y := Ref.mk s c τ
  have xeq : x.type = s.body.subst τ := same
  have yeq : y.type = s.body.subst τ := rfl
  have uniq := ((Inference.check_eq_some_iff v).mp hv).2
  have hxy := uniq (x.term xeq) (y.term yeq)
    (by rw [Ref.erase_term]; rfl) (by rw [Ref.erase_term]; rfl)
  have erase := congrArg Term.erase hxy
  rw [Ref.erase_term, Ref.erase_term] at erase
  exact diff (eq_of_heq (Ref.mk.inj (Linked.global.inj erase)).2.2)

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
