module

public import Silmaril.SSA.BaseStructure.Weakening.Defs

/-!
# Redirection and substitution

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

theorem specs_valid (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (f : Std.SEOp) :
    ((specs 𝔸).sp f).Valid ((specs 𝔸).fresh f) := by
  cases f with
  | alloc =>
    intro a b h hh g w j
    obtain ⟨O, hs, hO, hout⟩ := Std.allocSpec_valid a b h hh g w j
    refine ⟨O, hs, hO, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', eq, hd, hj, he, hp, hf⟩ := hout o ho
    exact ⟨B, x, h', w', eq, hd, hj, Or.inl he, hp, fun _ => hf trivial⟩
  | _ => exact Std.specs_valid _

/-- The standard machine validates every derivation for the weaker contracts. -/
theorem sound {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (d : Der (specs 𝔸) (HeapTypicality.effects 𝔸) j) : j.Valid :=
  Der.sound (Sg := specs 𝔸) Std.equivariant Std.noInvent Heap.w1 Std.w2 (specs_valid 𝔸)
    (fun _ _ _ _ h => h.elim) d

theorem val_ptr (x : Var Γ (.base .loc)) (γ : (Std.model 𝔸).env Γ) :
    (Std.model 𝔸).val (ptr x) γ = Val.name ((Std.model 𝔸).var x γ) := by
  simp only [ptr, Model.val]
  rfl

theorem input_post (x : Var Γ (.base .loc)) (f : Std.SEOp)
    (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) (e : Tm Std.sig .pure Γ ((specs 𝔸).sp f).G) :
    (((specs 𝔸).sp f).postAt (input x f v) e).Entails (((specs 𝔸).sp f).postAt v e) := by
  cases f with
  | alloc =>
    rintro ⟨γ, l⟩ w (hw | hw)
    · refine Or.inr ⟨(Std.model 𝔸).var x γ, ?_⟩
      change w = Heap.single l ((Std.model 𝔸).val (ptr x) γ) at hw
      rwa [val_ptr] at hw
    · exact Or.inr hw
  | _ => exact fun _ _ h => h

theorem input_pre (x : Var Γ (.base .loc)) (f : Std.SEOp)
    (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) (e : Tm Std.sig .pure Γ ((specs 𝔸).sp f).G) :
    ((specs 𝔸).sp f).preAt (input x f v) e = ((specs 𝔸).sp f).preAt v e := by
  cases f <;> rfl

theorem input_eq (x : Var Γ (.base .loc)) (f : Std.SEOp)
    {v u : Tm Std.sig .pure Γ (Std.sig.esrc f)} (h : (Std.model 𝔸).ValEq v u) :
    (Std.model 𝔸).ValEq (input x f v) (input x f u) := by
  cases f <;> first | exact h | exact fun _ => rfl

variable {Δ : Ctx Std.sig} {A B : Std.sig.Ty} {l : Std.sig.LTy} {P : Std.sig.CTy}

private theorem input_subst (f : Std.SEOp) (v : Tm Std.sig .pure Γ (Std.sig.esrc f))
    (x : Var Γ (.base .loc)) (y : Var Δ (.base .loc)) (σ : Subst Γ Δ) (h : σ x = .var y) :
    (input x f v).subst σ = input y f (v.subst σ) := by
  cases f <;> first | rfl | simp [input, ptr, Tm.subst, h]

private theorem lift_var (σ : Subst Γ Δ) {x : Var Γ (.base .loc)} {y : Var Δ (.base .loc)}
    (h : σ x = .var y) : σ.lift (A := A) (.s x) = .var (.s y) := by
  change (σ x).wk = _
  rw [h]
  rfl

theorem redirect_subst (r : RTm (Std.model 𝔸) Γ l P)
    (x : Var Γ (.base .loc)) (y : Var Δ (.base .loc)) (σ : Subst Γ Δ) (h : σ x = .var y) :
    (redirect x r).subst σ = redirect y (r.subst σ) := by
  induction r generalizing Δ <;>
    simp only [redirect, RTm.subst] <;>
    congr 1 <;> first
      | exact input_subst _ _ _ _ σ h
      | apply_assumption; first | assumption | exact lift_var σ h | exact lift_var _ (lift_var σ h)

theorem redirect_ren (r : RTm (Std.model 𝔸) Γ l P) (x : Var Γ (.base .loc)) (ρ : Ren Γ Δ) :
    redirect (ρ x) (r.ren ρ) = (redirect x r).ren ρ := by
  rw [← subst_ofRen, ← subst_ofRen, redirect_subst r x (ρ x) _ rfl]

theorem redirect_wk (r : RTm (Std.model 𝔸) Γ l P) (x : Var Γ (.base .loc)) :
    redirect (.s x) (r.wk (A := A)) = (redirect x r).wk :=
  redirect_ren r x Ren.wk

theorem redirect_ssubst {k : Std.sig.LTy} (r : RTm (Std.model 𝔸) Γ l P)
    (t : RTm (Std.model 𝔸) Γ k (.lab l)) (x : Var Γ (.base .loc)) :
    redirect x (r.ssubst t) = (redirect x r).ssubst (redirect x t) := by
  induction r generalizing k <;> simp_all [redirect, RTm.ssubst, redirect_wk]

end SSA.BaseStructure.Weakening.Proofs
