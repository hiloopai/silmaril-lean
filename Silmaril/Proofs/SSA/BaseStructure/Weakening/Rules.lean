module

public import Silmaril.SSA.BaseStructure.Weakening.Defs
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Terms

/-!
# Allocation redirection preserves every base rule

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

variable {A B : Std.sig.Ty} {l : Std.sig.LTy} {P : Std.sig.CTy} {x : Var Γ (.base .loc)}

private theorem input_wk (f : Std.SEOp) (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) :
    input (.s x) f (v.wk (B := A)) = (input x f v).wk := by
  cases f <;> rfl

private theorem redirect_swap (r : RTm (Std.model 𝔸) (B :: A :: Γ) l P) :
    redirect (.s (.s x)) (r.ren Ren.swap) = (redirect (.s (.s x)) r).ren Ren.swap :=
  redirect_ren r (.s (.s x)) Ren.swap

private theorem redirect_skip (r : RTm (Std.model 𝔸) (B :: Γ) l P) :
    redirect (.s (.s x)) (r.ren (Ren.wk (A := A)).lift) = (redirect (.s x) r).ren Ren.wk.lift :=
  redirect_ren r (.s x) Ren.wk.lift

private theorem redirect_one (r : RTm (Std.model 𝔸) (A :: Γ) l P) (v : Tm Std.sig .pure Γ A) :
    redirect x (r.subst₁ v) = (redirect (.s x) r).subst₁ v :=
  (redirect_subst r (.s x) x ((Subst.id Γ).cons v) rfl).symm

private theorem redirect_two (r : RTm (Std.model 𝔸) (B :: A :: Γ) l P)
    (v : Tm Std.sig .pure Γ A) (w : Tm Std.sig .pure Γ B) :
    redirect x (r.subst₂ v w) = (redirect (.s (.s x)) r).subst₂ v w :=
  (redirect_subst r (.s (.s x)) x (((Subst.id Γ).cons v).cons w) rfl).symm

private theorem redirect_top (r : RTm (Std.model 𝔸) (B :: Γ) l P) (v : Tm Std.sig .pure (A :: Γ) B) :
    redirect (.s x) (r.substTop v) = (redirect (.s x) r).substTop v :=
  (redirect_subst r (.s x) (.s x) (Subst.wk.cons v) rfl).symm

private theorem redirect_pair (r : RTm (Std.model 𝔸) (.prod A B :: Γ) l P) :
    redirect (.s (.s x)) (r.subst Subst.pair) = (redirect (.s x) r).subst Subst.pair :=
  (redirect_subst r (.s x) (.s (.s x)) Subst.pair rfl).symm

private theorem redirect_havoc (Q : Assn (Std.model 𝔸) Γ) (r : RTm (Std.model 𝔸) Γ l .reg) :
    redirect x (RTm.havoc Q r) = RTm.havoc Q (redirect x r) := by
  simp only [redirect, RTm.havoc, redirect_wk]

private theorem input_framed (x : Var Γ (.base .loc)) (f : Std.SEOp)
    (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) (e : Tm Std.sig .pure Γ ((specs 𝔸).sp f).G)
    (F : Assn (Std.model 𝔸) Γ) :
    ((((specs 𝔸).sp f).postAt (input x f v) e).star F.wk).Entails
      ((((specs 𝔸).sp f).postAt v e).star F.wk) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  exact ⟨p, q, input_post x f v e γ hp, hq, j⟩

set_option maxHeartbeats 3600000 in
/-- Every base rule preserves derivability after changing the stored pointer. -/
theorem redirect_der {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (d : Der (specs 𝔸) (HeapTypicality.effects 𝔸) j) (x : Var (ctx j) (.base .loc)) :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (redirected j x) := by
  induction d with
  | ax _ _ h => exact h.elim
  | par h₁ h₂ ht hu _ _ _ ih => exact .par h₁ h₂ ht hu (ih (.s (.s x)))
  | op v e _ ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x _ v e]
    exact .op (input x _ v) e (.conseq (ih (.s x)) (input_framed x _ v e _))
  | opFresh v e hf _ ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x _ v e]
    exact .opFresh (input x _ v) e hf (.conseq (ih (.s x))
      (fun γ w h => ⟨input_framed x _ v e _ γ h.1, h.2⟩))
  | @congOp Γ l L f v v' e F r r' hv _ ih =>
    simp only [ctx] at x
    simp only [redirected, redirect, ← input_pre x f v e]
    exact .congOp e (input_eq x f hv) (.conseqEq (ih (.s x)) (input_framed x f v e F))
  | exReg _ ih | exLab _ ih | exEq _ ih =>
    simp only [ctx] at x
    specialize ih (.s x)
    simp only [redirected, redirect_wk] at ih ⊢
    rule_by_tag SSA.Ref.Der; assumption
  | fixTotal ρ hρ hwf _ _ ih ih' =>
    simp only [ctx] at x
    specialize ih' (.s x)
    simp only [redirected, redirect_wk] at ih'
    exact .fixTotal ρ hρ hwf (ih x) ih'
  | fixUnique ρ hρ hwf _ _ _ iht ihs ih =>
    simp only [ctx] at x
    specialize iht (.s x)
    specialize ih x
    simp only [redirected, redirect_wk, redirect_ssubst, redirect] at iht ih ⊢
    exact .fixUnique ρ hρ hwf iht (ihs x) ih
  | _ =>
    simp only [ctx] at x
    simp only [ctx, redirected, redirect_ssubst, redirect_wk, redirect_one, redirect_two,
      redirect_pair, redirect_top, redirect_swap, redirect_skip, input_wk, redirect_havoc,
      redirect] at *
    rule_by_tag SSA.Ref.Der <;> first | assumption | apply_assumption

end SSA.BaseStructure.Weakening.Proofs
