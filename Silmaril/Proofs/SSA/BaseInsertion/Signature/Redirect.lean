module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Take

/-!
# Redirect only the user action

Adapts Silmaril's `BaseStructure.Weakening` to Neel Krishnaswami's
base calculus with an additional instruction. Built-in heap operations
and the isolated threads in `par` are unchanged.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

def input (x : Var Γ loc) :
    (f : Op) → Tm sig .pure Γ (sig.esrc f) → Tm sig .pure Γ (sig.esrc f)
  | .reserve, _ => ptr x
  | .builtin _, v => v

def redirect : {Γ : Ctx sig} → {l : sig.LTy} → {P : sig.CTy} →
    Var Γ (.base .loc) → RTm (model N) Γ l P → RTm (model N) Γ l P
  | _, _, _, _, .stoup => .stoup
  | _, _, _, x, .fst t => .fst (redirect x t)
  | _, _, _, x, .snd t => .snd (redirect x t)
  | _, _, _, x, .pair t s => .pair (redirect x t) (redirect x s)
  | _, _, _, _, .top => .top
  | _, _, _, x, .lam r => .lam (redirect (.s x) r)
  | _, _, _, x, .fix s t => .fix (redirect x s) (redirect x t)
  | _, _, _, x, .app t v => .app (redirect x t) v
  | _, _, _, x, .let_ v r => .let_ v (redirect (.s x) r)
  | _, _, _, x, .op f v r => .op f (input x f v) (redirect (.s x) r)
  | _, _, _, x, .letpair v r => .letpair v (redirect (.s (.s x)) r)
  | _, _, _, x, .case v r s => .case v (redirect (.s x) r) (redirect (.s x) s)
  | _, _, _, _, .abort v => .abort v
  | _, _, _, x, .slet t u => .slet (redirect x t) (redirect x u)
  | _, _, _, x, .inhale A P r => .inhale A P (redirect (.s x) r)
  | _, _, _, x, .exhale A P r => .exhale A P (redirect (.s x) r)
  | _, _, _, x, .observe A P r => .observe A P (redirect (.s x) r)
  | _, _, _, x, .new r => .new (redirect (.s x) r)
  | _, _, _, x, .par r s t => .par r s (redirect (.s (.s x)) t)

def redirected (j : Judg (model N) (effects N)) :
    Var (ctx j) (.base .loc) → Judg (model N) (effects N) :=
  match j with
  | .reg m L r P ε => fun x => .reg m L (redirect x r) P ε
  | .lab m L t M => fun x => .lab m L (redirect x t) M
  | .eqReg L r s P => fun x => .eqReg L (redirect x r) (redirect x s) P
  | .eqLab L t u M => fun x => .eqLab L (redirect x t) (redirect x u) M

theorem input_post (x : Var Γ (.base .loc)) (f : Op)
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G) :
    (((specs N).sp f).postAt (input x f v) e).Entails (((specs N).sp f).postAt v e) := by
  cases f with
  | reserve =>
    rintro ⟨γ, l⟩ w (hw | hw)
    · refine Or.inr ⟨(model N).var x γ, ?_⟩
      change w = Heap.single l ((model N).val (ptr x) γ) at hw
      rwa [val_ptr] at hw
    · exact Or.inr hw
  | _ => exact fun _ _ h => h

theorem input_pre (x : Var Γ (.base .loc)) (f : Op)
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G) :
    ((specs N).sp f).preAt (input x f v) e = ((specs N).sp f).preAt v e := by
  cases f <;> rfl

theorem input_eq (x : Var Γ (.base .loc)) (f : Op)
    {v u : Tm sig .pure Γ (sig.esrc f)} (h : (model N).ValEq v u) :
    (model N).ValEq (input x f v) (input x f u) := by
  cases f <;> first | exact h | exact fun _ => rfl

variable {Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy} {P : sig.CTy}

private theorem input_subst (f : Op) (v : Tm sig .pure Γ (sig.esrc f))
    (x : Var Γ (.base .loc)) (y : Var Δ (.base .loc)) (σ : Subst Γ Δ) (h : σ x = .var y) :
    (input x f v).subst σ = input y f (v.subst σ) := by
  cases f <;> first | rfl | simp [input, ptr, Tm.subst, h]

private theorem lift_var (σ : Subst Γ Δ) {x : Var Γ (.base .loc)} {y : Var Δ (.base .loc)}
    (h : σ x = .var y) : σ.lift (A := A) (.s x) = .var (.s y) := by
  change (σ x).wk = _
  rw [h]
  rfl

theorem redirect_subst (r : RTm (model N) Γ l P)
    (x : Var Γ (.base .loc)) (y : Var Δ (.base .loc)) (σ : Subst Γ Δ) (h : σ x = .var y) :
    (redirect x r).subst σ = redirect y (r.subst σ) := by
  induction r generalizing Δ <;>
    simp only [redirect, RTm.subst] <;>
    congr 1 <;> first
      | exact input_subst _ _ _ _ σ h
      | apply_assumption; first | assumption | exact lift_var σ h | exact lift_var _ (lift_var σ h)

theorem redirect_ren (r : RTm (model N) Γ l P) (x : Var Γ (.base .loc)) (ρ : Ren Γ Δ) :
    redirect (ρ x) (r.ren ρ) = (redirect x r).ren ρ := by
  rw [← subst_ofRen, ← subst_ofRen, redirect_subst r x (ρ x) _ rfl]

theorem redirect_wk (r : RTm (model N) Γ l P) (x : Var Γ (.base .loc)) :
    redirect (.s x) (r.wk (A := A)) = (redirect x r).wk :=
  redirect_ren r x Ren.wk

theorem redirect_ssubst {k : sig.LTy} (r : RTm (model N) Γ l P)
    (t : RTm (model N) Γ k (.lab l)) (x : Var Γ (.base .loc)) :
    redirect x (r.ssubst t) = (redirect x r).ssubst (redirect x t) := by
  induction r generalizing k <;> simp_all [redirect, RTm.ssubst, redirect_wk]

end SSA.BaseInsertion.Signature.Proofs
