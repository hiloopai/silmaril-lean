module

public import Silmaril.SSA.BasePreservation.Coarse.Defs

/-! Push the chosen ghost witness through separating frames and read-only invariants. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {Q : Assn (model N) (A :: Γ)} {v : Tm sig .pure Γ A} {r : RTm (model N) (A :: Γ) l .reg}

private def HasPart (Q : Assn (model N) (A :: Γ)) (γ : (model N).env Γ) (w : Heap N) :=
  ∃ a p f, p ∈ Q.sat (γ, a) ∧ Join p f w

private theorem part_join {γ : (model N).env Γ} {p q w : Heap N} (h : HasPart Q γ p) (j : Join p q w) :
    HasPart Q γ w := by
  obtain ⟨a, u, f, hu, hf⟩ := h
  obtain ⟨g, _, hg⟩ := join_assoc hf j
  exact ⟨a, u, g, hu, hg⟩

private theorem skip (γ : (model N).env Γ) (b : (model N).ty B) (a : (model N).ty A) :
    (Q.ren (Ren.wk (A := B)).lift).sat ((γ, b), a) = Q.sat (γ, a) := by
  simp only [Assn.ren, Assn.map, (model N).renEnv_lift, (model N).renEnv_wk]

private def Owned : Site.J N → Prop
  | .reg (Γ := Γ) _ _ t P _ => ∀ A (Q : Assn (model N) (A :: Γ)) r, t = .observe A Q r →
      ∀ γ w, w ∈ P.sat γ → HasPart Q γ w
  | _ => True

private theorem owned {j : Site.J N} (d : Proven j) : Owned j := by
  induction d with
  | observe e _ _ _ =>
    rintro A Q r h γ w ⟨p, f, hp, _, hj⟩
    cases h
    exact ⟨_, p, f, hp, hj⟩
  | eqEffectReg _ _ _ ih _ _ | forgetReg _ ih | subEffectReg _ _ ih | narrowReg _ _ ih
  | thenReg _ _ ih => exact ih
  | conseq _ hp ih => exact fun _ _ _ h γ w hw => ih _ _ _ h γ w (hp γ hw)
  | or _ _ ih k => exact fun _ _ _ h γ w hw => hw.elim (ih _ _ _ h γ w) (k _ _ _ h γ w)
  | exReg _ ih =>
    rintro A Q r rfl γ w ⟨b, hb⟩
    obtain ⟨a, p, f, hp, hj⟩ := ih _ _ _ rfl (γ, b) w hb
    exact ⟨a, p, f, by rwa [skip] at hp, hj⟩
  | bot => exact fun _ _ _ _ _ _ h => h.elim
  | frameReg _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, hp, _, hj⟩
    exact part_join (ih _ _ _ h γ p hp) hj
  | roInv _ _ _ _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, ⟨hp, _⟩, _, hj⟩
    exact part_join (ih _ _ _ h γ p hp) hj
  | _ => first | exact trivial | intro _ _ _ h; cases h

theorem has_part (d : Proven (.reg μ L (.observe A Q r) P ε))
    {γ : (model N).env Γ} {w : Heap N} (h : w ∈ P.sat γ) :
    ∃ a p f, p ∈ Q.sat (γ, a) ∧ Join p f w :=
  owned d _ _ _ rfl γ w h

private theorem witness_eq (hf : ∀ γ, (Q.fam γ).Functional) {γ : (model N).env Γ} {a : (model N).ty A}
    {p f w : Heap N} (hp : p ∈ Q.sat (γ, a)) (j : Join p f w) (hw : w ∈ (enabled Q v).sat γ) :
    a = (model N).val v γ := by
  obtain ⟨q, _, hq, _, hj⟩ := hw
  exact hf γ (join_comm j) (join_comm hj) hp hq

private theorem shrink (hf : ∀ γ, (Q.fam γ).Functional) {γ : (model N).env Γ}
    {p q w : Heap N} (h : HasPart Q γ p) (j : Join p q w) (hw : w ∈ (enabled Q v).sat γ) :
    p ∈ (enabled Q v).sat γ := by
  obtain ⟨a, u, f, hu, hj⟩ := h
  obtain ⟨_, _, hj'⟩ := join_assoc hj j
  rw [witness_eq hf hu hj' hw] at hu
  exact ⟨u, f, hu, trivial, hj⟩

private theorem enabled_skip (v : Tm sig .pure Γ A) :
    enabled (Q.ren (Ren.wk (A := B)).lift) (v.ren Ren.wk) = (enabled Q v).wk := by
  refine Assn.ext fun ⟨γ, b⟩ => ?_
  have eq : ((Q.ren (Ren.wk (A := B)).lift).subst (v.ren Ren.wk)).sat (γ, b) = (Q.subst v).sat γ := by
    change (Q.ren (Ren.wk (A := B)).lift).sat ((γ, b), (model N).val (v.ren Ren.wk) (γ, b)) = _
    rw [skip, Model.val_ren, Model.renEnv_wk]
    rfl
  simp only [enabled, Assn.star, Assn.wk, Assn.map, eq, Assn.top]

private def Head : Site.J N → Prop
  | .reg (Γ := Γ) μ L t P ε => ∀ A (Q : Assn (model N) (A :: Γ)) r, t = .observe A Q r →
      (∀ γ, (Q.fam γ).Functional) → ∀ v, Proven (.reg μ L (r.subst₁ v) (P.and (enabled Q v)) ε)
  | _ => True

private theorem heads {j : Site.J N} (d : Proven j) : Head j := by
  induction d with
  | @observe μ Γ l L A Q F r ε e _ t _ =>
    rintro B U u eq hf v
    cases eq
    have h : Proven (.reg μ L (r.subst₁ v) (((Q.subst e).star F).and (enabled Q v)) ε) := by
      refine beta_one (heapSubst N) (Q := Assn.eqTop e) v ?_ (.conseq t (fun _ _ h => ⟨h.1.1, h.2⟩))
      rintro γ w ⟨⟨_, _, hp, _, hj⟩, hv⟩
      exact (witness_eq hf hp hj hv).symm
    exact .subEffectReg h ⟨fun h => h.2, fun h => h.2, fun h => h.2⟩
  | @eqEffectReg μ Γ l L P _ _ _ _ d e t ih _ _ =>
    rintro A Q r rfl hf v
    have n := ih A Q r rfl hf v
    have g := Der.observeLaw (R := P.and (enabled Q v)) v r hf (fun _ _ h => h.2)
      (.conseq (toMode_reg d (Mode.Below.part _)) (fun _ _ h => h.1))
      (toMode_reg n (Mode.Below.part _))
    exact .eqEffectReg n (.transReg (.symmReg g) (.conseqEq e (fun _ _ h => h.1)))
      (.conseq t (fun _ _ h => h.1))
  | conseq _ hp ih =>
    exact fun _ _ _ h f v => .conseq (ih _ _ _ h f v) (fun γ _ a => ⟨hp γ a.1, a.2⟩)
  | narrowReg _ hl ih => exact fun _ _ _ h f v => .narrowReg (ih _ _ _ h f v) hl
  | or _ _ ih ik =>
    exact fun _ _ _ h f v => .conseq (.or (ih _ _ _ h f v) (ik _ _ _ h f v))
      (fun _ _ a => a.1.elim (fun b => .inl ⟨b, a.2⟩) (fun b => .inr ⟨b, a.2⟩))
  | @exReg μ Γ l L B P t ε _ ih =>
    rintro A Q r rfl hf v
    have hf' : ∀ δ, ((Q.ren (Ren.wk (A := B)).lift).fam δ).Functional := by
      rintro ⟨γ, b⟩ w u p z q a c h k hp hq
      change p ∈ (Q.ren (Ren.wk (A := B)).lift).sat ((γ, b), a) at hp
      change q ∈ (Q.ren (Ren.wk (A := B)).lift).sat ((γ, b), c) at hq
      rw [skip] at hp hq
      exact hf γ h k hp hq
    have h := ih _ _ (r.ren Ren.wk.lift) rfl hf' (v.ren Ren.wk)
    rw [subst₁_wk, enabled_skip] at h
    refine .conseq (.exReg h) ?_
    rintro γ w ⟨⟨b, hp⟩, ha⟩
    exact ⟨b, hp, ha⟩
  | bot => exact fun _ _ _ _ _ _ => .conseq .bot (fun _ _ h => h.1)
  | frameReg d F ih =>
    rintro _ _ _ h f v
    refine .conseq (.frameReg (ih _ _ _ h f v) F) ?_
    rintro γ _ ⟨⟨p, q, hp, hq, hj⟩, hw⟩
    exact ⟨p, q, ⟨hp, shrink f (owned d _ _ _ h γ p hp) hj hw⟩, hq, hj⟩
  | roInv d hr G F δ ih =>
    rintro _ _ _ h f v
    refine .conseq (.roInv (ih _ _ _ h f v) hr G F δ) ?_
    rintro γ _ ⟨⟨p, q, ⟨hp, hg⟩, hq, hj⟩, hw⟩
    exact ⟨p, q, ⟨⟨hp, shrink f (owned d _ _ _ h γ p hp) hj hw⟩, hg⟩, hq, hj⟩
  | subEffectReg _ he ih => exact fun _ _ _ h f v => .subEffectReg (ih _ _ _ h f v) he
  | thenReg _ δ ih => exact fun _ _ _ h f v => .thenReg (ih _ _ _ h f v) δ
  | forgetReg _ ih => exact fun _ _ _ h f v => .forgetReg (ih _ _ _ h f v)
  | _ => first | exact trivial | intro _ _ _ h; cases h

theorem contract (hf : ∀ γ, (Q.fam γ).Functional) (hp : P.Entails (enabled Q v))
    (d : Proven (.reg μ L (.observe A Q r) P ε)) :
    Proven (.reg μ L (r.subst₁ v) P ε) ∧ Proven (.eqReg L (.observe A Q r) (r.subst₁ v) P) := by
  have h := Der.conseq (heads d _ _ _ rfl hf v) (P' := P) (fun γ _ a => ⟨a, hp γ a⟩)
  exact ⟨h, .observeLaw v r hf hp (toMode_reg d (Mode.Below.part _)) (toMode_reg h (Mode.Below.part _))⟩

theorem unit {Q : Assn (model N) (.unit :: Γ)} {r : RTm (model N) (.unit :: Γ) l .reg}
    (d : Proven (.reg μ L (.observe .unit Q r) P ε)) :
    Proven (.reg μ L (r.subst₁ .unit) P ε) ∧ Proven (.eqReg L (.observe .unit Q r) (r.subst₁ .unit) P) := by
  refine contract (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_ d
  intro γ w hw
  obtain ⟨_, p, f, hp, hj⟩ := owned d _ _ _ rfl γ w hw
  exact ⟨p, f, hp, trivial, hj⟩

end SSA.BasePreservation.Coarse.Proofs
