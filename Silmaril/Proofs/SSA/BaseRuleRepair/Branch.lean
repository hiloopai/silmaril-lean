module

public import Silmaril.SSA.RuleCorrespondence.Control

/-!
# Rewriting the scrutinee of a typed case

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {m : Mode} {P : Assn I Γ} {A B : S.Ty} {v w : Tm S .pure Γ (.sum A B)}
  {r : RTm I (A :: Γ) l .reg} {s : RTm I (B :: Γ) l .reg} {ε δ : E.E Γ}

-- Retain the pure equality as a filter on each precondition of the derivation.
private inductive Change : RTm I Γ l .reg → RTm I Γ l .reg → Assn I Γ → Prop
  | mk {A B : S.Ty} (v w : Tm S .pure Γ (.sum A B)) (r : RTm I (A :: Γ) l .reg)
      (s : RTm I (B :: Γ) l .reg) : Change (.case v r s) (.case w r s) (.eq v w)

private theorem lifted {a b : RTm I Γ l .reg} {U : Assn I Γ} (c : Change a b U) (C : S.Ty) :
    Change (a.wk (A := C)) b.wk U.wk := by
  cases c with
  | mk v w r s =>
    have e : (Assn.eq (I := I) v w).wk (A := C) = Assn.eq (v.ren Ren.wk) (w.ren Ren.wk) := by
      apply Assn.ext
      rintro ⟨γ, x⟩
      simp only [Assn.wk, Assn.map, Assn.eq, Assn.pure, Model.val_ren, Model.renEnv_wk]
    rw [e]
    exact .mk _ _ _ _

-- Adapt the single-hole rewrite of RuleCorrespondence.Control.
private theorem changed {a b : RTm I Γ l .reg} {U : Assn I Γ} (c : Change a b U)
    (d : Der Sg E (.reg m L a P ε)) (d' : Der Sg E (.reg m L b (P.and U) δ)) :
    Der Sg E (.eqReg L a b (P.and U)) := by
  cases c with
  | @mk A B v w r s =>
    let σ : Subst Γ (.sum A B :: Γ) := Subst.ofRen Ren.wk
    let body := RTm.case (.var .z) (r.subst σ.lift) (s.subst σ.lift)
    have ev : ∀ x : Tm S .pure Γ (.sum A B), body.subst₁ x = .case x r s := by
      intro x
      simp only [body, σ, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure, Subst.cons,
        subst_subst, ← Subst.lift_comp, Subst.wk_comp_cons, Subst.lift_id, RuleCorrespondence.subst_identity]
    have h := Der.rewrite (Sg := Sg) (𝓔 := E) (L := L) (P := P.and (.eq v w))
      (ε := ε) (ε' := δ) body (v := v) (w := w) (fun _ ⟨_, hw⟩ => hw.2)
    rw [ev, ev] at h
    exact h ((toMode_reg d (.part _)).conseq (fun _ _ hw => hw.1)) (toMode_reg d' (.part _))

private def Stable (Sg : Specs I) : Judg I E → Prop
  | .reg μ L a P ε => ∀ b U, Change a b U → Der Sg E (.reg μ L b (P.and U) ε)
  | _ => True

private theorem stable {x : Judg I E} (d : Der Sg E x) : Stable Sg x := by
  induction d
  all_goals try exact trivial
  all_goals intro b U c
  case conseq h ih => exact .conseq (ih b U c) (fun γ _ hw => ⟨h γ hw.1, hw.2⟩)
  case narrowReg h ih => exact .narrowReg (ih b U c) h
  case bot => exact .conseq .bot (fun _ _ hw => hw.1)
  case or ih ik =>
    refine .conseq (.or (ih b U c) (ik b U c)) ?_
    rintro _ _ ⟨h | h, hu⟩
    · exact Or.inl ⟨h, hu⟩
    · exact Or.inr ⟨h, hu⟩
  case exReg ih =>
    refine .conseq (.exReg (ih _ _ (lifted c _))) ?_
    rintro _ _ ⟨⟨x, hx⟩, hu⟩
    exact ⟨x, hx, hu⟩
  case frameReg F ih =>
    refine .conseq (.frameReg (ih b U c) F) ?_
    cases c
    rintro _ _ ⟨⟨x, y, hx, hy, j⟩, hu⟩
    exact ⟨x, y, ⟨hx, hu⟩, hy, j⟩
  case thenReg δ ih => exact .thenReg (ih b U c) δ
  case roInv hr G F δ ih =>
    refine .conseq (.roInv (ih b U c) hr G F δ) ?_
    cases c
    rintro _ _ ⟨⟨x, y, ⟨hx, hg⟩, hy, j⟩, hu⟩
    exact ⟨x, y, ⟨⟨hx, hu⟩, hg⟩, hy, j⟩
  case forgetReg ih => exact .forgetReg (ih b U c)
  -- Even if subeffecting depends on the precondition, rewrite at the
  -- filtered domain and transfer the original effect by equality.
  case subEffectReg d h ih =>
    have new := ih b U c
    exact .eqEffectReg new (changed c d new).symmReg
      ((toMode_reg (d.subEffectReg h) (.part _)).conseq (fun _ _ hw => hw.1))
  case eqEffectReg d e t ih _ _ =>
    have new := ih b U c
    exact .eqEffectReg new (changed c d new).symmReg
      ((toMode_reg (Der.eqEffectReg d e t) (.part _)).conseq (fun _ _ hw => hw.1))
  all_goals cases c
  case case.mk d d' _ _ w =>
    refine .case (.conseq d ?_) (.conseq d' ?_)
    · rintro _ _ ⟨⟨hp, e⟩, hi⟩
      exact ⟨hp, Eq.trans e hi⟩
    · rintro _ _ ⟨⟨hp, e⟩, hi⟩
      exact ⟨hp, Eq.trans e hi⟩

/-- A scrutinee equality only on the current domain preserves mode and effect
and yields the equation. The typing need not end in the case rule. -/
theorem change_case (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ)
    (d : Der Sg E (.reg m L (.case v r s) P ε)) :
    Der Sg E (.reg m L (.case w r s) P ε) ∧ Der Sg E (.eqReg L (.case v r s) (.case w r s) P) := by
  have c := Change.mk v w r s
  have h := stable d _ _ c
  have ent : P.Entails (P.and (.eq v w)) := fun γ a ha => ⟨ha, eq γ ⟨a, ha⟩⟩
  exact ⟨h.conseq ent, (changed c d h).conseqEq ent⟩

/-- Select the left branch from the §4.1 endpoint typings and the scrutinee equality. -/
theorem branch_left {x : Tm S .pure Γ A} (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inl x) γ)
    (d : Der Sg E (.reg .part L (.case v r s) P ε)) (ht : Der Sg E (.reg .part L (r.subst₁ x) P δ)) :
    Der Sg E (.eqReg L (.case v r s) (r.subst₁ x) P) := by
  obtain ⟨hw, e⟩ := change_case eq d
  exact e.transReg (.sumBetaL hw ht)

/-- Symmetric branch selection. -/
theorem branch_right {x : Tm S .pure Γ B} (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inr x) γ)
    (d : Der Sg E (.reg .part L (.case v r s) P ε)) (ht : Der Sg E (.reg .part L (s.subst₁ x) P δ)) :
    Der Sg E (.eqReg L (.case v r s) (s.subst₁ x) P) := by
  obtain ⟨hw, e⟩ := change_case eq d
  exact e.transReg (.sumBetaR hw ht)

end SSA.BaseRuleRepair.Proofs
