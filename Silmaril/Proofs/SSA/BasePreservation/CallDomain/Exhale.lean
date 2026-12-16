module

public import Silmaril.SSA.BasePreservation.CallDomain.Defs

/-!
# Changing an exhale family under an exact selected footprint

Adapts the head induction for observation in Silmaril's Coarse.Contract.
At an effect transfer the exact footprint lets us factor the current
precondition and use Krishnaswami's exhaleWeaken equation.
-/

public section

namespace SSA.BasePreservation.CallDomain.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {V X Y : Assn (model N) (A :: Γ)} {v : Tm sig .pure Γ A} {μ ν : Mode}
  {L : LTyR (model N) Γ l} {R : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {ε η : Fx}

private abbrev Det (V : Assn (model N) (A :: Γ)) := ∀ γ, (V.fam γ).Determinate

private theorem smaller (h : V.Entails X) (d : Det X) : Det V :=
  fun γ _ _ _ _ _ _ _ j k a b => d γ j k (h _ a) (h _ b)

private structure Change (V X Y : Assn (model N) (A :: Γ)) (v : Tm sig .pure Γ A) (μ : Mode) : Prop where
  left : V.Entails X
  right : V.Entails Y
  side : V = X ∨ V = Y
  source : Det X
  target : Det Y
  exactPart : HeapTypicality.Exact (V.subst v)
  total : μ = .tot → Y.Entails X

private def rest (P R : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {f | ∃ p w, p ∈ P.sat γ ∧ w ∈ R.sat γ ∧ Join p f w}
  smul_mem π γ _ h := by
    obtain ⟨p, w, hp, hw, j⟩ := h
    exact ⟨π • p, π • w, P.smul_mem π γ _ hp, R.smul_mem π γ _ hw, NomSepAlg.join_smul π j⟩

private theorem factor (P : Assn (model N) Γ) (he : HeapTypicality.Exact P)
    (hp : R.Entails (P.star .top)) : P.star (rest P R) = R := by
  refine Assn.ext fun γ => Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨p, f, h, q, j⟩
    obtain ⟨u, x, hu, hx, k⟩ := q
    rw [he γ hu h] at k
    rwa [join_func j k]
  · intro h
    obtain ⟨p, f, h', _, j⟩ := hp γ h
    exact ⟨p, f, h', ⟨p, w, h', h, j⟩, j⟩

private theorem compareHead (h : Change V X Y v ν) (hp : R.Entails ((V.subst v).star .top))
    (d : Proven (.reg μ L (.exhale A X r) R ε)) (t : Proven (.reg ν L (.exhale A Y r) R η)) :
    Proven (.eqReg L (.exhale A X r) (.exhale A Y r) R) := by
  rw [← factor _ h.exactPart hp] at d t ⊢
  have a := toMode_reg d (Mode.Below.part _)
  have b := toMode_reg t (Mode.Below.part _)
  rcases h.side with rfl | rfl
  · exact .symmReg (.exhaleWeaken v r h.right h.target b a)
  · exact .exhaleWeaken v r h.left h.source a b

private theorem skip (γ : (model N).env Γ) (b : (model N).ty B) (a : (model N).ty A) :
    (X.ren (Ren.wk (A := B)).lift).sat ((γ, b), a) = X.sat (γ, a) := by
  simp only [Assn.ren, Assn.map, (model N).renEnv_lift, (model N).renEnv_wk]

private theorem selected_wk (v : Tm sig .pure Γ A) :
    (V.ren (Ren.wk (A := B)).lift).subst (v.ren Ren.wk) = (V.subst v).wk := by
  refine Assn.ext fun ⟨γ, b⟩ => ?_
  change (V.ren (Ren.wk (A := B)).lift).sat ((γ, b), (model N).val (v.ren Ren.wk) (γ, b)) = _
  rw [skip, Model.val_ren, Model.renEnv_wk]
  rfl

private theorem det_wk (h : Det X) : Det (X.ren (Ren.wk (A := B)).lift) := by
  rintro ⟨γ, b⟩ w u p z q a c j k hp hq
  change p ∈ (X.ren (Ren.wk (A := B)).lift).sat ((γ, b), a) at hp
  change q ∈ (X.ren (Ren.wk (A := B)).lift).sat ((γ, b), c) at hq
  rw [skip] at hp hq
  exact h γ j k hp hq

private theorem Change.wk (h : Change V X Y v ν) :
    Change (V.ren (Ren.wk (A := B)).lift) (X.ren Ren.wk.lift) (Y.ren Ren.wk.lift) (v.ren Ren.wk) ν := by
  refine ⟨fun _ => h.left _, fun _ => h.right _, ?_, det_wk h.source, det_wk h.target, ?_,
    fun he _ => h.total he _⟩
  · exact h.side.imp (congrArg _) (congrArg _)
  · rw [selected_wk]
    exact fun _ => h.exactPart _

private def HasPart (X : Assn (model N) (A :: Γ)) (γ : (model N).env Γ) (w : Heap N) :=
  ∃ a p f, p ∈ X.sat (γ, a) ∧ Join p f w

private theorem part_join {γ : (model N).env Γ} {p q w : Heap N} (h : HasPart X γ p) (j : Join p q w) :
    HasPart X γ w := by
  obtain ⟨a, u, f, hu, hf⟩ := h
  obtain ⟨g, _, hg⟩ := join_assoc hf j
  exact ⟨a, u, g, hu, hg⟩

private def Owned : Site.J N → Prop
  | .reg (Γ := Γ) _ _ t P _ => ∀ A (X : Assn (model N) (A :: Γ)) r, t = .exhale A X r →
      ∀ γ w, w ∈ P.sat γ → HasPart X γ w
  | _ => True

private theorem owned {j : Site.J N} (d : Proven j) : Owned j := by
  induction d with
  | exhale | refillTotal =>
    rintro A X r h γ w ⟨p, f, hp, _, hj⟩
    cases h
    exact ⟨_, p, f, hp, hj⟩
  | eqEffectReg _ _ _ ih _ _ | forgetReg _ ih | subEffectReg _ _ ih | narrowReg _ _ ih
  | thenReg _ _ ih => exact ih
  | conseq _ hp ih => exact fun _ _ _ h γ w hw => ih _ _ _ h γ w (hp γ hw)
  | or _ _ ih k => exact fun _ _ _ h γ w hw => hw.elim (ih _ _ _ h γ w) (k _ _ _ h γ w)
  | exReg _ ih =>
    rintro A X r rfl γ w ⟨b, hb⟩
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

private noncomputable def has (V : Assn (model N) (A :: Γ)) (v : Tm sig .pure Γ A) :=
  (V.subst v).star .top

private theorem found (h : Change V X Y v ν) {γ : (model N).env Γ} {a : (model N).ty A}
    {p f w : Heap N} (hp : p ∈ X.sat (γ, a)) (j : Join p f w) (hw : w ∈ (has V v).sat γ) :
    a = (model N).val v γ ∧ p ∈ V.sat (γ, a) := by
  obtain ⟨q, g, hq, _, k⟩ := hw
  obtain ⟨he, rfl⟩ := h.source γ (join_comm j) (join_comm k) hp (h.left _ hq)
  exact ⟨he, by rw [join_cancel j k, he]; exact hq⟩

private theorem shrink (h : Change V X Y v ν) {γ : (model N).env Γ}
    {p q w : Heap N} (hp : HasPart X γ p) (j : Join p q w) (hw : w ∈ (has V v).sat γ) :
    p ∈ (has V v).sat γ := by
  obtain ⟨a, u, f, hu, hj⟩ := hp
  obtain ⟨_, _, k⟩ := join_assoc hj j
  obtain ⟨he, hh⟩ := found h hu k hw
  rw [he] at hh
  exact ⟨u, f, hh, trivial, hj⟩

private theorem recast (h : Change V X Y v ν) (e : Tm sig .pure Γ A) (F : Assn (model N) Γ) :
    (((X.subst e).star F).and (has V v)).Entails ((Y.subst e).star F) := by
  rintro γ w ⟨⟨p, f, hp, hf, j⟩, hw⟩
  exact ⟨p, f, h.right _ (found h hp j hw).2, hf, j⟩

private def Head : Site.J N → Prop
  | .reg (Γ := Γ) μ L t R ε => ∀ A (X : Assn (model N) (A :: Γ)) r, t = .exhale A X r →
      ∀ ν, Mode.Below ν μ → ∀ V Y v, Change V X Y v ν →
      Proven (.reg ν L (.exhale A Y r) (R.and (has V v)) ε)
  | _ => True

private theorem heads {j : Site.J N} (d : Proven j) : Head j := by
  induction d with
  | exhale e _ t _ =>
    rintro A X r he ν hm V Y v h
    cases he
    exact .conseq (.exhale e h.target (toMode_reg t hm)) (recast h e _)
  | refillTotal e _ hr t _ =>
    rintro A X r he ν _ V Y v h
    cases he
    apply Der.conseq _ (recast h e _)
    cases ν with
    | tot => exact .refillTotal e h.target (fun γ p hp => hr γ p (h.total rfl γ hp)) t
    | part =>
      refine .exhale e h.target (.inhale (.conseq (.forgetReg t) ?_))
      rintro γ w ⟨p, f, hp, ⟨hf, he⟩, j⟩
      exact ⟨⟨p, f, hp, hf, j⟩, he⟩
  | @eqEffectReg μ Γ l L R _ _ _ _ d eq t ih _ _ =>
    rintro A X r rfl ν hm V Y v h
    have b := ih A X r rfl ν hm V Y v h
    have g := compareHead h (R := R.and (has V v)) (fun _ _ hw => hw.2)
      (.conseq d (fun _ _ hw => hw.1)) b
    exact .eqEffectReg b (.transReg (.symmReg g) (.conseqEq eq (fun _ _ hw => hw.1)))
      (.conseq t (fun _ _ hw => hw.1))
  | conseq _ hp ih =>
    exact fun _ _ _ he _ hm _ _ _ h =>
      .conseq (ih _ _ _ he _ hm _ _ _ h) (fun γ _ a => ⟨hp γ a.1, a.2⟩)
  | narrowReg _ hl ih =>
    exact fun _ _ _ he _ hm _ _ _ h => .narrowReg (ih _ _ _ he _ hm _ _ _ h) hl
  | or _ _ ih k =>
    exact fun _ _ _ he _ hm _ _ _ h => .conseq (.or (ih _ _ _ he _ hm _ _ _ h) (k _ _ _ he _ hm _ _ _ h))
      (fun _ _ a => a.1.elim (fun b => .inl ⟨b, a.2⟩) (fun b => .inr ⟨b, a.2⟩))
  | @exReg μ Γ l L B R t ε _ ih =>
    rintro A X r rfl ν hm V Y v h
    have d := ih _ _ (r.ren Ren.wk.lift) rfl _ hm _ _ _ h.wk
    simp only [has, selected_wk] at d
    refine .conseq (.exReg (r := .exhale A Y r) d) ?_
    rintro γ w ⟨⟨b, hp⟩, ha⟩
    exact ⟨b, hp, ha⟩
  | bot => exact fun _ _ _ _ _ _ _ _ _ _ => .conseq .bot (fun _ _ h => h.1)
  | frameReg d F ih =>
    rintro _ _ _ he _ hm _ _ _ h
    refine .conseq (.frameReg (ih _ _ _ he _ hm _ _ _ h) F) ?_
    rintro γ _ ⟨⟨p, q, hp, hq, j⟩, hw⟩
    exact ⟨p, q, ⟨hp, shrink h (owned d _ _ _ he γ p hp) j hw⟩, hq, j⟩
  | roInv d hr G F δ ih =>
    rintro _ _ _ he _ hm _ _ _ h
    refine .conseq (.roInv (ih _ _ _ he _ hm _ _ _ h) hr G F δ) ?_
    rintro γ _ ⟨⟨p, q, ⟨hp, hg⟩, hq, j⟩, hw⟩
    exact ⟨p, q, ⟨⟨hp, shrink h (owned d _ _ _ he γ p hp) j hw⟩, hg⟩, hq, j⟩
  | subEffectReg _ ht ih =>
    exact fun _ _ _ he _ hm _ _ _ h => .subEffectReg (ih _ _ _ he _ hm _ _ _ h) ht
  | thenReg _ δ ih =>
    exact fun _ _ _ he _ hm _ _ _ h => .thenReg (ih _ _ _ he _ hm _ _ _ h) δ
  | forgetReg _ ih =>
    exact fun _ _ _ he _ hm _ _ _ h => ih _ _ _ he _ (hm.trans (.part .tot)) _ _ _ h
  | _ => first | exact trivial | intro _ _ _ he; cases he

private theorem change (h : Change V X Y v ν) (hm : Mode.Below ν μ) (hp : R.Entails ((V.subst v).star .top))
    (d : Proven (.reg μ L (.exhale A X r) R ε)) :
    Proven (.reg ν L (.exhale A Y r) R ε) ∧ Proven (.eqReg L (.exhale A X r) (.exhale A Y r) R) := by
  have b := Der.conseq (P' := R) (heads d _ _ _ rfl _ hm _ _ _ h) (fun γ _ a => ⟨a, hp γ a⟩)
  exact ⟨b, compareHead h hp d b⟩

theorem tighten (hv : V.Entails X) (hd : ∀ γ, (X.fam γ).Determinate) (he : HeapTypicality.Exact (V.subst v))
    (hp : R.Entails ((V.subst v).star .top)) (d : Proven (.reg μ L (.exhale A X r) R ε)) :
    Proven (.reg μ L (.exhale A V r) R ε) ∧ Proven (.eqReg L (.exhale A X r) (.exhale A V r) R) :=
  change ⟨hv, fun _ _ => id, .inr rfl, hd, smaller hv hd, he, fun _ => hv⟩ (.refl μ) hp d

theorem loosen (hv : V.Entails X) (hd : ∀ γ, (X.fam γ).Determinate) (he : HeapTypicality.Exact (V.subst v))
    (hp : R.Entails ((V.subst v).star .top)) (d : Proven (.reg μ L (.exhale A V r) R ε)) :
    Proven (.reg .part L (.exhale A X r) R ε) ∧ Proven (.eqReg L (.exhale A V r) (.exhale A X r) R) :=
  change ⟨fun _ _ => id, hv, .inl rfl, smaller hv hd, hd, he, fun h => by cases h⟩ (.part μ) hp d

end SSA.BasePreservation.CallDomain.Proofs
