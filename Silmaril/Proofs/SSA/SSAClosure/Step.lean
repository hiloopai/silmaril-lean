module

public import Silmaril.SSA.SSAClosure.Semantics.Defs

/-! Correctness of local data movement and every instruction in a source activation. -/

public section

namespace SSA.Closure.Proofs

open Schema
open CategoryTheory CartesianMonoidalCategory

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M)

private theorem first_val {A B : M.T} (v : Tm M.sig .pure Γ (.prod A B)) (γ : I.ctx Γ) :
    I.model.interpP v.pr₁ γ = (I.model.interpP v γ).1 := by
  rw [Tm.pr₁, Interp.interpP, Interp.interpP]
  rfl

private theorem pair_val {A B : M.T} (v : Tm M.sig .pure Γ A) (w : Tm M.sig .pure Γ B) (γ : I.ctx Γ) :
    I.model.interpP (.pair v w) γ = (I.model.interpP v γ, I.model.interpP w γ) := by
  rw [Interp.interpP]
  rfl

private theorem second_val {A B : M.T} (v : Tm M.sig .pure Γ (.prod A B)) (γ : I.ctx Γ) :
    I.model.interpP v.pr₂ γ = (I.model.interpP v γ).2 := by
  rw [Tm.pr₂, Interp.interpP, Interp.interpP]
  rfl

theorem capture_eval (E : Ctx M.sig) (ρ : Ren E Γ) (γ : I.ctx Γ) :
    I.model.interpP (capture E ρ).tm γ = I.pack E (I.model.ren ρ γ) := by
  induction E with
  | nil => rfl
  | cons A E ih =>
    refine (pair_val I (capture E (Ren.wk.comp ρ)).tm (.var (ρ .z)) γ).trans ?_
    rw [ih, Interp.interpP, Runtime.pack, Interp.ren]
    rfl

private theorem inject_eval {k : M.Kind} {E : Ctx M.sig}
    (v : Tm M.sig .pure Γ (.prod (frame E) (M.arg k))) (γ : I.ctx Γ) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (k, E)),
      I.model.interpP (inject i v) γ = tag i (I.model.interpP v γ)
  | _, .here => by erw [inject, tag, Interp.interpP]; rfl
  | _, .there i => by
    erw [inject, tag, Interp.interpP]
    exact congrArg Sum.inr (inject_eval v γ i)

theorem request_inject {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Γ) (a : Tm M.sig .pure Γ (M.arg k)) (γ : I.ctx Γ) :
    I.pop (.request k) (I.close i ρ γ, I.model.interpP a γ) =
      I.model.interpP (inject i (.pair (capture E ρ).tm a)) γ := by
  erw [I.request_eq, Runtime.close, resume, Datum.load_store, Call.encode]
  erw [inject_eval, pair_val, capture_eval]
  rfl

theorem unpack_eval (E : Ctx M.sig) (v : Tm M.sig .pure Γ (frame E)) (γ : I.ctx Γ) :
    I.model.subst (unpack E v) γ = I.locals E (I.model.interpP v γ) := by
  induction E with
  | nil => rfl
  | cons A E ih =>
    rw [unpack, Interp.subst_cons]
    exact Prod.ext ((ih v.pr₁).trans (congrArg (I.locals E) (first_val I v γ))) (second_val I v γ)

private theorem pure_let {A B : M.T} (v : Tm M.sig .pure Γ A) (t : Tm M.sig .imp (A :: Γ) B)
    (γ : I.ctx Γ) :
    I.model.interp (.let_ v.up t) γ = I.model.interp t (γ, I.model.interpP v γ) := by
  rw [Interp.interp, I.model.interp_up, TypeModel.rel.pure_bind]
  rfl

private theorem singleton (v w : Outcome I R) :
    outcomes I R v ∈ ({outcomes I R w} : Set _) ↔ v ∈ ({w} : Set _) :=
  (outcomes I R).injective.eq_iff

theorem step_iff (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    outcomes I R v ∈ I.model.interp b.step γ ↔ v ∈ b.eval I γ := by
  induction b with
  | ret a =>
    rw [Body.step, Interp.interp_up, Interp.interpP]
    exact singleton I v (.inl _)
  | call f a =>
    rw [Body.step, Interp.interp_up, Interp.interpP, Interp.interpP, Interp.interpP]
    change outcomes I R v ∈ ({Sum.inr (I.pop (.request _) (I.model.interpP f.tm γ, I.model.interpP a.tm γ))} : Set _) ↔ _
    rw [I.request_eq (I.model.interpP f.tm γ) (I.model.interpP a.tm γ)]
    exact singleton I v (.inr _)
  | abort a => exact (I.model.interpP a.tm γ).elim
  | let_ a b ih =>
    rw [Body.step, pure_let]
    exact ih _
  | pop p a b ih =>
    rw [Body.step, pure_let, Interp.interpP]
    exact ih _
  | label i ρ b ih =>
    rw [Body.step, pure_let, Interp.interpP]
    change outcomes I R v ∈ I.model.interp b.step
      (γ, I.pop (.save i) (I.model.interpP (capture _ ρ).tm γ)) ↔ _
    rw [capture_eval]
    exact ih _
  | eop f a b ih =>
    rw [Body.step, Interp.interp, Interp.interp, Interp.interp_up, TypeModel.rel.pure_bind]
    change (∃ y ∈ I.effectOp f (I.model.interpP a.tm γ),
      outcomes I R v ∈ I.model.interp b.step (γ, y)) ↔ _
    exact exists_congr fun y => and_congr_right fun _ => ih (γ, y)
  | letpair a b ih =>
    rw [Body.step, Interp.interp, Interp.interp_up, TypeModel.rel.pure_bind]
    exact ih _
  | case a l r il ir =>
    rw [Body.step, Interp.interp, Interp.interp_up, TypeModel.rel.pure_bind]
    change outcomes I R v ∈ Sum.elim (fun x => I.model.interp l.step (γ, x))
      (fun x => I.model.interp r.step (γ, x)) (I.model.interpP a.tm γ) ↔ _
    rw [Body.eval]
    cases I.model.interpP a.tm γ with
    | inl x => exact il _
    | inr x => exact ir _

end SSA.Closure.Proofs
