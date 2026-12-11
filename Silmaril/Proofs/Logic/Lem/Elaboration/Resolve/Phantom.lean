module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Instances.Thms

/-! # Specializing every residual instance of a resolved application -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs.Phantom
open Core Directives.Inline
open Elaboration.Phantom (Forwarded slots)
variable {F : Fragment} {n m d : Nat}

private def specialize (σ : Fin n → Ty m) : {d : Nat} → Linked F n d → Linked F m d
  | _, .var i => .var i
  | _, .bool b => .bool b
  | _, .global r => .global (instRef σ r)
  | _, .lam a t => .lam (a.subst σ) (specialize σ t)
  | _, .app t u => .app (specialize σ t) (specialize σ u)

private theorem erase_cast {Γ : Ctx n d} {a b : Ty n} (eq : a = b) (t : Term F Γ a) :
    (eq ▸ t : Term F Γ b).erase = t.erase := by cases eq; rfl

private theorem erase (σ : Fin n → Ty m) {Γ : Ctx n d} {Δ : Ctx m d}
    (h : InstCtx σ Γ Δ) {a : Ty n} (t : Term F Γ a) :
    (instantiate σ h t).erase = specialize σ t.erase := by
  induction t with
  | var i => rw [instantiate, erase_cast]; rfl
  | bool _ => rfl
  | global r => exact Ref.erase_term ..
  | lam _ ih => simp only [instantiate, Term.erase, specialize, ih]
  | app _ _ ih ik => exact congrArg₂ Linked.app (ih h) (ik h)

private theorem slots_specialize (σ : Fin n → Ty m) (l : Linked F n d) :
    slots (specialize σ l) = (slots l).map (·.subst σ) := by
  induction l <;> simp [specialize, slots, instRef, List.map_map, Function.comp_def, *]

open Inference in
private theorem generated (σ : Fin n → Ty m) (ρ : Nat → Ty n)
    (Γ : Fin d → Pattern 0) (k : Nat) (u : Expr F d) :
    specialize σ ((generate Γ k u).link ρ) = (generate Γ k u).link (fun x => (ρ x).subst σ) := by
  induction u generalizing k <;> simp [generate, specialize, instRef, *]

open Inference in
private theorem linked (σ : Fin n → Ty m) (ρ : Nat → Ty n) {p : Result F 0 0} {u : Expr F 0}
    (h : infer Fin.elim0 u = some p) :
    specialize σ (p.link Fin.elim0 ρ) = p.link Fin.elim0 (fun x => (ρ x).subst σ) := by
  unfold infer at h
  obtain ⟨μ, _, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Result.link, generated, Pattern.decode_instance]

private theorem residual (xs : List Nat) (ar : xs.length = n) (ρ : Nat → Ty m) :
    ∃ σ : Fin n → Ty m, ∀ x ∈ xs, ((ar ▸ Inference.Pattern.quantify xs) x).subst σ = ρ x := by
  subst n
  refine ⟨fun i => ρ xs[i.val], ?_⟩
  intro x hx
  have hi := List.idxOf_lt_length_iff.mpr hx
  simp only [Inference.Pattern.quantify, hi, ↓reduceDIte, Ty.subst, List.getElem_idxOf]

variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {ps : List String}
  {a : Ty ps.length} {t : Term w.frag Fin.elim0 a}

theorem forwarded (h : Forwarded w ns e ps t.erase) (σ : Fin ps.length → Ty m) :
    slots (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) t).erase = List.ofFn σ := by
  rw [erase, slots_specialize, h.2.2.1, List.map_ofFn]
  rfl

private theorem args_eq {σ τ : Fin n → Ty m} (same : List.ofFn σ = List.ofFn τ) : σ = τ := by
  funext i
  simpa using congrArg (fun xs : List (Ty m) => xs[i.val]?) same

theorem instances (h : Forwarded w ns e ps t.erase) {b : Ty m} (v : Term w.frag Fin.elim0 b) :
    Resolved w ns [] e (Inference.forget v.erase) ↔
      ∃! σ : Fin ps.length → Ty m, (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) t).erase = v.erase := by
  obtain ⟨p, ok, ar, saved⟩ := h.2.2.2
  constructor
  · intro r
    obtain ⟨ρ, eq, _⟩ := (Inference.infer_closed_principal ok _ _).mp ⟨r.unique h.1, v.erase_typed⟩
    obtain ⟨σ, all⟩ := residual p.residuals ar ρ
    have inst : (instantiate (Δ := Fin.elim0) σ (fun i => i.elim0) t).erase = v.erase := by
      rw [erase, saved, linked σ _ ok]
      exact ((Inference.Result.link_eq_iff ok _ _ _).mpr all).trans eq
    refine ⟨σ, inst, fun τ hτ => ?_⟩
    apply args_eq
    rw [← forwarded h τ, ← forwarded h σ, hτ, inst]
  · rintro ⟨σ, eq, _⟩
    rw [← eq, forget_instance]
    exact h.1

theorem instance_value (h : Forwarded w ns e ps t.erase)
    (σ : Fin ps.length → Ty m) (v : Term w.frag Fin.elim0 (a.subst σ))
    (r : Resolved w ns [] e (Inference.forget v.erase)) (args : slots v.erase = List.ofFn σ)
    (M : Interpretation w.frag) (δ : TyEnv m) :
    letI := M.types
    HEq (v.value M.terms δ) (t.value M.terms fun i => (σ i).denote δ) := by
  obtain ⟨τ, eq, _⟩ := (instances h v).mp r
  have same := args_eq ((forwarded h τ).symm.trans ((congrArg slots eq).trans args))
  subst τ
  rw [← Term.erase_injective eq]
  let _ := M.types
  exact eval_instantiate M.terms δ σ t _ _ _ (fun i => i.elim0)

theorem holds_iff {t : Term w.frag (n := ps.length) Fin.elim0 .bool}
    (h : Forwarded w ns e ps t.erase) (M : Interpretation w.frag) :
    t.close.holds M ↔ ∀ k (u : Term w.frag (n := k) Fin.elim0 .bool),
      Resolved w ns [] e (Inference.forget u.erase) → u.close.holds M := by
  constructor
  · intro holds k u r
    obtain ⟨σ, eq, _⟩ := (instances h u).mp r
    have agree := Term.erase_injective eq
    let _ := M.types
    intro δ ρ
    have ev := eval_instantiate M.terms δ σ t (fun i => i.elim0) ρ (fun i => i.elim0) (fun i => i.elim0)
    exact agree ▸ (eq_of_heq ev).trans (holds _ _)
  · exact fun all => all ps.length t h.1

theorem claim_holds_iff {v : World} (q : Obligation v) {fuel hook}
    (ok : Elaboration.Phantom.claim? fuel q.origin hook q.scope q.source = some q.body)
    (M : Interpretation v.frag) :
    q.sentence.holds M ↔ ∀ k (u : Term q.origin.frag (n := k) Fin.elim0 .bool),
      Resolved q.origin q.scope [] q.source.val (Inference.forget u.erase) →
        u.close.holds (M.reduct q.extension.hom) := by
  rw [Obligation.sentence, Sentence.holds_map]
  unfold Elaboration.Phantom.claim? at ok
  split at ok
  · rename_i ps t h _
    rw [← Option.some.inj ok]
    exact holds_iff h _
  · contradiction

end Silmaril.Logic.Lem.Elaboration.Proofs.Phantom
