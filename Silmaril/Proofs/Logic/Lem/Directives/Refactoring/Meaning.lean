module

public import Silmaril.Logic.Lem.Directives.Refactoring.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
import Silmaril.Logic.Lem.CrossTarget.Compound.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Proofs
open Core Elaboration Standard.VerifiedTargets Lem.Development

variable {w u v : World} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
  {e : Extension w u} {f : Extension w v} {x : Term u.frag Γ a} {y : Term v.frag Γ a}
  {P Q : InstallPolicy} {C B : Contract w.frag}

private theorem expand_eval {p : Term w.frag Γ a} (h : Expanded e x p)
    {D : TypeModel} {M : Model u.frag} (adm : Interpretation.mk D M ∈ (follow P e C).admitted)
    (δ : TyEnv n) (ρ : Env δ Γ) :
    (Linker.beta (Inline.eta p)).eval (M.reduct e.hom) δ ρ = x.eval M δ ρ := by
  rw [Linker.eval_beta, Inline.eval_eta, ← Term.eval_map, show p.map e.hom = _ from h]
  exact unfold_eval e adm primitivesOnly x δ ρ

theorem eval (h : Compared e f x y) {D : TypeModel} {M : Model u.frag} {N : Model v.frag}
    (left : Interpretation.mk D M ∈ (follow P e C).admitted)
    (right : Interpretation.mk D N ∈ (follow Q f B).admitted)
    (base : M.reduct e.hom = N.reduct f.hom) (δ : TyEnv n) (ρ : Env δ Γ) :
    x.eval M δ ρ = y.eval N δ ρ := by
  obtain ⟨p, q, hp, hq, same⟩ := h
  rw [← expand_eval hp left, ← expand_eval hq right, base, same]

private theorem at_types {D : TypeModel} (h : u.types = D) :
    Interpretation.mk D (u.runtimeAt h) = runtime u := by cases h; rfl

private theorem pinned_at (e : Extension w u) :
    Interpretation.mk w.types (u.runtimeAt e.types_eq) ∈ (follow pinned e (fixed w)).admitted := by
  rw [at_types, runtime_admitted]
  exact ⟨rfl, fun _ h => h.elim⟩

theorem run (h : Compared e f x y) (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    x.eval (u.runtimeAt e.types_eq) δ ρ = y.eval (v.runtimeAt f.types_eq) δ ρ :=
  eval h (pinned_at e) (pinned_at f) (e.runtime_reduct.trans f.runtime_reduct.symm) δ ρ

private theorem global_value {s : Scheme} (sym : u.frag.Const s)
    {D : TypeModel} (M : @Model D u.frag) (δ : TyEnv s.arity) :
    (Indreln.Binders.global (n := s.arity) sym).value M δ = M s sym δ :=
  eq_of_heq ((Ref.mk s sym Ty.param).eval_term s.body.subst_id M δ _)

theorem symbols {s : Scheme} {c : u.frag.Const s} {c' : v.frag.Const s}
    (h : Compared (Γ := Fin.elim0) e f (Indreln.Binders.global (n := s.arity) c) (Indreln.Binders.global c')) :
    u.runtimeAt e.types_eq s c = v.runtimeAt f.types_eq s c' :=
  funext fun δ => (global_value c (u.runtimeAt e.types_eq) δ).symm.trans
    ((run h δ _).trans (global_value c' (v.runtimeAt f.types_eq) δ))

private theorem at_claim (c : Claim u) {D : TypeModel} (h : u.types = D) :
    @Term.value _ D _ _ (u.runtimeAt h) c.term Fin.elim0 = c.run := by cases h; rfl

theorem claims {l : Claim u} {r : Claim v} (h : Compared e f l.term r.term) :
    l.run = r.run :=
  (at_claim l e.types_eq).symm.trans ((run h Fin.elim0 _).trans (at_claim r f.types_eq))

theorem holds {p : Sentence u.frag} {q : Sentence v.frag} (h : Corresponds e f p q) :
    p.holds (runtime u) ↔ q.holds (runtime v) := by
  cases h with
  | closed eq => rw [concrete_iff, concrete_iff, eq]
  | represented h => exact h.holds_iff
  | matrix cmp =>
    rw [← at_types e.types_eq, ← at_types f.types_eq]
    exact forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq (congrArg (· = true) (run cmp δ ρ))

end Silmaril.Logic.Lem.Directives.Refactoring.Proofs
