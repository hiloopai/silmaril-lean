module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect

/-!
# Preservation of all base inference steps under redirection

The induction adapts Silmaril's `BaseStructure.Weakening.redirect_der`.
Use ordinary and redirected typings at the two endpoints of a heap rule.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

variable {A B : sig.Ty} {l : sig.LTy} {P : sig.CTy} {x : Var Γ (.base .loc)}

private theorem input_wk (f : Op) (v : Tm sig .pure Γ (sig.esrc f)) :
    input (.s x) f (v.wk (B := A)) = (input x f v).wk := by
  cases f <;> rfl

private theorem redirect_swap (r : RTm (model N) (B :: A :: Γ) l P) :
    redirect (.s (.s x)) (r.ren Ren.swap) = (redirect (.s (.s x)) r).ren Ren.swap :=
  redirect_ren r (.s (.s x)) Ren.swap

private theorem redirect_skip (r : RTm (model N) (B :: Γ) l P) :
    redirect (.s (.s x)) (r.ren (Ren.wk (A := A)).lift) = (redirect (.s x) r).ren Ren.wk.lift :=
  redirect_ren r (.s x) Ren.wk.lift

private theorem redirect_one (r : RTm (model N) (A :: Γ) l P) (v : Tm sig .pure Γ A) :
    redirect x (r.subst₁ v) = (redirect (.s x) r).subst₁ v :=
  (redirect_subst r (.s x) x ((Subst.id Γ).cons v) rfl).symm

private theorem redirect_two (r : RTm (model N) (B :: A :: Γ) l P)
    (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B) :
    redirect x (r.subst₂ v w) = (redirect (.s (.s x)) r).subst₂ v w :=
  (redirect_subst r (.s (.s x)) x (((Subst.id Γ).cons v).cons w) rfl).symm

private theorem redirect_top (r : RTm (model N) (B :: Γ) l P) (v : Tm sig .pure (A :: Γ) B) :
    redirect (.s x) (r.substTop v) = (redirect (.s x) r).substTop v :=
  (redirect_subst r (.s x) (.s x) (Subst.wk.cons v) rfl).symm

private theorem redirect_pair (r : RTm (model N) (.prod A B :: Γ) l P) :
    redirect (.s (.s x)) (r.subst Subst.pair) = (redirect (.s x) r).subst Subst.pair :=
  (redirect_subst r (.s x) (.s (.s x)) Subst.pair rfl).symm

private theorem redirect_havoc (Q : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) :
    redirect x (RTm.havoc Q r) = RTm.havoc Q (redirect x r) := by
  simp only [redirect, RTm.havoc, redirect_wk]

private theorem input_framed (x : Var Γ (.base .loc)) (f : Op)
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G)
    (F : Assn (model N) Γ) :
    ((((specs N).sp f).postAt (input x f v) e).star F.wk).Entails
      ((((specs N).sp f).postAt v e).star F.wk) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  exact ⟨p, q, input_post x f v e γ hp, hq, j⟩


theorem heap_redirect {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}
    (h : HeapRule P r s) (x : Var Γ loc) : HeapRule P (redirect x r) (redirect x s) := by
  cases h with
  | commute f g v u e e' t hp =>
    simp only [redirect, input_wk, redirect_swap]
    apply HeapRule.commute f g _ _ e e'
    rwa [input_pre, input_pre]
  | _ =>
    simp only [redirect, input, redirect_wk, redirect_one, redirect_havoc]
    first | rule_by_tag SSA.BaseInsertion.Signature.HeapRule; assumption | rule_by_tag SSA.BaseInsertion.Signature.HeapRule

theorem havoc_redirect {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}
    (h : HavocRule P r s) (x : Var Γ loc) : HavocRule P (redirect x r) (redirect x s) := by
  cases h with
  | commute f Q v e r hf hq hp =>
    simp only [redirect_havoc, redirect]
    apply HavocRule.commute f Q _ e _ hf hq
    rwa [input_pre]
  | past f Q v e r hq hp =>
    simp only [redirect_havoc, redirect]
    apply HavocRule.past f Q _ e _ hq
    rwa [input_pre]

/-- Semantic equations may only be used as a target of the interpretation. -/
abbrev rich (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with ax := fun L r s P => EqReg L r s P }

structure Paired (X : Judg (model N) (effects N) → Prop) (j : Judg (model N) (effects N)) : Prop where
  original : X j
  changed : ∀ x, X (redirected j x)

abbrev Both (j : Judg (model N) (effects N)) := Paired (Der (rich N) (effects N)) j

theorem lift_step {c} {j : Judg (model N) (effects N)}
    (d : Step (specs N) (effects N) (Der (rich N) (effects N)) c j) :
    Der (rich N) (effects N) j := by
  cases d with
  | ax _ _ h => exact h.elim
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

set_option maxHeartbeats 3600000 in
theorem redirect_step {X : Judg (model N) (effects N) → Prop}
    (go : ∀ {b i}, Step (specs N) (effects N) X b i → X i)
    {c} {j : Judg (model N) (effects N)}
    (d : Step (specs N) (effects N) (Paired X) c j) (x : Var (ctx j) loc) :
    Step (specs N) (effects N) X c (redirected j x) := by
  cases d with
  | ax _ _ h => exact h.elim
  | par h₁ h₂ ht hu ih => exact .par h₁.original h₂.original ht hu (ih.changed (.s (.s x)))
  | op v e ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x _ v e]
    exact .op (input x _ v) e (go (.conseq (ih.changed (.s x)) (input_framed x _ v e _)))
  | opFresh v e hf ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x _ v e]
    exact .opFresh (input x _ v) e hf (go (.conseq (ih.changed (.s x))
      (fun γ w h => ⟨input_framed x _ v e _ γ h.1, h.2⟩)))
  | @congOp Γ l L f v v' e F r r' hv ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x f v e]
    exact .congOp e (input_eq x f hv) (go (.conseqEq (ih.changed (.s x)) (input_framed x f v e F)))
  | exReg ih | exLab ih | exEq ih =>
    simp only [ctx] at x
    have ih := ih.changed (.s x)
    simp only [redirected, redirect_wk] at ih ⊢
    rule_by_tag SSA.BaseStructure.Step; assumption
  | fixTotal ρ hρ hwf ih ih' =>
    simp only [ctx] at x
    have ih' := ih'.changed (.s x)
    simp only [redirected, redirect_wk] at ih'
    exact .fixTotal ρ hρ hwf (ih.changed x) ih'
  | fixUnique ρ hρ hwf iht ihs ih =>
    simp only [ctx] at x
    have iht := iht.changed (.s x)
    have ih := ih.changed x
    simp only [redirected, redirect_wk, redirect_ssubst, redirect] at iht ih ⊢
    exact .fixUnique ρ hρ hwf iht (ihs.changed x) ih
  | _ =>
    clear go
    try casesm* Paired _ _
    simp only [ctx] at x
    simp only [ctx, redirected, redirect_ssubst, redirect_wk, redirect_one, redirect_two,
      redirect_pair, redirect_top, redirect_swap, redirect_skip, input_wk, redirect_havoc,
      redirect] at *
    rule_by_tag SSA.BaseStructure.Step <;> first | assumption | apply_assumption

theorem red_step {c} {j : Judg (model N) (effects N)}
    (d : Step (specs N) (effects N) Both c j) (x : Var (ctx j) loc) :
    Der (rich N) (effects N) (redirected j x) :=
  lift_step (redirect_step lift_step d x)

end SSA.BaseInsertion.Signature.Proofs
