module

public import Silmaril.SSA.Krishnaswami.Conc.MetaCommExhale.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaCommExhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem proof_mem_liftA_ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)} {γ : I.env Γ} {y : I.ty Y}
    {a : I.ty A} {q : LPart 𝔸 W T.Fml} :
    q ∈ (liftA T (Q.ren Ren.wk.lift)).sat ((γ, y), a) ↔ q ∈ (liftA T Q).sat (γ, a) := by
  have e : (Q.ren Ren.wk.lift).sat ((γ, y), a) = Q.sat (γ, a) := by
    show Q.sat (I.renEnv Ren.wk.lift ((γ, y), a)) = _
    rw [I.renEnv_lift, I.renEnv_wk]
  exact ⟨fun h => ⟨e ▸ h.1, h.2⟩, fun h => ⟨e ▸ h.1, h.2⟩⟩

theorem CEffAlg.proof_wk_seq_exhale {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.exhale (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.exhale ε) := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_exhale]

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem CDerOn.proof_ren_swap_typing (hq : R .conseq) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {A B : S.Ty} {r : CTm T (B :: A :: Γ) l .reg} {X : CAssn T (B :: A :: Γ)}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r X (𝓔.wk (𝓔.wk ε)))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.swap) (X.ren Ren.swap) (𝓔.wk (𝓔.wk ε))) := by
  have hr := h.ren_typing hq hE hE' trivial Ren.swap
  have eL : (L.wk (A := B)).wk (A := A) = (L.wk (A := A)).wk.ren Ren.swap := by
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.ren_ren,
      LTyR.ren_ren, LTyR.ren_ren]
    rfl
  have eε : 𝓔.wk (A := A) (𝓔.wk (A := B) ε) = 𝓔.ren Ren.swap (𝓔.wk (𝓔.wk ε)) := by
    rw [𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.ren_ren, 𝓔.ren_ren, 𝓔.ren_ren]
    rfl
  rw [eL, eε]
  exact hr

theorem GenReg.proof_exhale_inv_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (r : CTm T (B :: Γ) l .reg), t = .exhale B Q r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro B Q r ht
    subst ht
    obtain ⟨e₁, F₁, ε₁, rfl, rfl, hd, h₀⟩ := CStep.exhale_inv hc hs
    refine h₀.block_reg hS hμ hL.wk (fun δ f hf => ?_)
      (hF (CEffAlg.le_wk (𝓔.le_trans (CEffAlg.le_seq_right _ _ _) hle))
        fun δ ⟨_, _, w, _, hw, _⟩ => ⟨w, hw⟩)
    obtain ⟨γ, b⟩ := δ
    obtain ⟨q, w, hq, hw, hj⟩ := hf
    obtain ⟨q', f', hq', hf', hj'⟩ := hP γ hw
    have eb : b = I.val e₁ γ :=
      (hd γ (join_comm (lpart_join_iff.1 hj).1) (join_comm (lpart_join_iff.1 hj').1)
        hq.1 hq'.1).1
    have ef : f = f' := frame_eq_of_determinate (hd γ) hq (b' := I.val e₁ γ)
      ⟨hq'.1, hq'.2⟩ hj hj'
    refine ⟨ef ▸ hf', ?_⟩
    show b = T.parts.val e₁ γ
    rw [T.val_eq]
    exact eb
  | or _ _ hP ih₁ ih₂ =>
    intro B Q r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ Q r ht) (ih₂ Q r ht))
      fun δ _ ⟨q, w, hq, hw, hj⟩ =>
        (hP δ.1 hw).imp (fun h => ⟨q, w, hq, h, hj⟩) fun h => ⟨q, w, hq, h, hj⟩
  | ex _ hP ih =>
    intro B Q r ht
    subst ht
    refine .conseq (hS _ rfl) _
      (CDerOn.exReg_under (hS _ rfl) (hS _ rfl) hE hE' (ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift)
        rfl)) fun δ f ⟨q, w, hq, hw, hj⟩ => ?_
    obtain ⟨y, hy⟩ := hP δ.1 hw
    obtain ⟨γ, b⟩ := δ
    exact ⟨y, q, w, proof_mem_liftA_ren_wk_lift.2 hq, hy, hj⟩
  | bot hP =>
    intro B Q r _
    exact .of_bot hS fun δ _ ⟨_, _, _, hw, _⟩ => (hP δ.1 hw).elim

theorem GenReg.proof_exhalable_aux (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (r : CTm T (B :: Γ) l .reg), t = .exhale B Q r →
      Assn.Exhalable (T := T) Q P := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro B Q r ht γ w hw
    subst ht
    obtain ⟨e₁, F₁, ε₁, rfl, rfl, hd, h₀⟩ := CStep.exhale_inv hc hs
    obtain ⟨q, f, hq, _, hj⟩ := hP γ hw
    exact ⟨I.val e₁ γ, q, f, ⟨hq.1, hq.2⟩, hj⟩
  | or _ _ hP ih₁ ih₂ =>
    intro B Q r ht γ w hw
    exact (hP γ hw).elim (ih₁ Q r ht γ w) (ih₂ Q r ht γ w)
  | ex _ hP ih =>
    intro B Q r ht γ w hw
    subst ht
    obtain ⟨y, hy⟩ := hP γ hw
    obtain ⟨b, q, f, hq, hj⟩ := ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift) rfl (γ, y) w hy
    exact ⟨b, q, f, proof_mem_liftA_ren_wk_lift.1 hq, hj⟩
  | bot hP =>
    intro B Q r _ γ w hw
    exact (hP γ hw).elim

theorem CDerOn.proof_exhale_sem (hS : ∀ c, c.isGen = true → R c) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (hx : R .exhale) {B : S.Ty} {Q : Assn I (B :: Γ)}
    {r : CTm T (B :: Γ) l .reg} (hd : ∀ γ, (Q.fam γ).Determinate)
    (hex : Assn.Exhalable (T := T) Q P)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q r) P (𝓔.seq 𝓔.exhale ε)) := by
  have hr := h.ren_typing (hS _ rfl) hE hE' trivial (Ren.wk (A := B)).lift
  have hr' : CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := B)).wk (r.ren Ren.wk.lift)
      ((Assn.exhaled Q P).ren Ren.wk.lift) (𝓔.wk (𝓔.wk ε))) := by
    have eL : (L.wk (A := B)).wk (A := B) = (L.wk (A := B)).ren Ren.wk.lift := by
      rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.ren_ren, LTyR.ren_ren]
      rfl
    have eε : 𝓔.wk (A := B) (𝓔.wk (A := B) ε) = 𝓔.ren Ren.wk.lift (𝓔.wk ε) := by
      rw [𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.ren_ren, 𝓔.ren_ren]
      rfl
    rw [eL, eε]
    exact hr
  have hb : CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := B)).wk (r.ren Ren.wk.lift)
      ((Assn.exhaled Q P).wk.and (Assn.eqTop (.var .z))) (𝓔.wk (𝓔.wk ε))) := by
    refine .conseq (hS _ rfl) _ hr' fun δ f hf => ?_
    obtain ⟨⟨γ, b⟩, b'⟩ := δ
    obtain ⟨hf, eb⟩ := hf
    have eb' : b' = b := by
      have eb₁ : b' = T.parts.val (.var .z) (γ, b) := eb
      rw [Model.val_var] at eb₁
      exact eb₁
    subst eb'
    show f ∈ (Assn.exhaled Q P).sat (T.parts.renEnv Ren.wk.lift ((γ, b'), b'))
    rw [T.parts.renEnv_lift, T.parts.renEnv_wk]
    exact hf
  have h₁ := CDerOn.exhale hx _ (.var .z) (Assn.determinate_ren_wk_lift hd) hb
  rw [CEffAlg.proof_wk_seq_exhale] at h₁
  refine .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h₁) fun γ w hw => ?_
  obtain ⟨b, q, f, hq, hj⟩ := hex γ w hw
  refine ⟨b, q, f, ⟨?_, hq.2⟩, ⟨q, w, hq, hw, hj⟩, hj⟩
  show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, b), I.val (.var .z) (γ, b)))
  rw [I.renEnv_lift, I.renEnv_wk, Model.val_var]
  exact hq.1

variable (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hF hS hI hE hE'

theorem CDerOn.proof_exhale_inv' {B : S.Ty} {Q : Assn I (B :: Γ)} {r : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q r) P ε)) :
    Assn.Exhalable (T := T) Q P ∧
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε)) :=
  ⟨GenReg.proof_exhalable_aux (h.gen_reg hS hI hE hE') Q r rfl,
    GenReg.proof_exhale_inv_aux hF hS hE hE' (h.gen_reg hS hI hE hE') Q r rfl⟩

theorem CDerOn.proof_exhale_exhale (hx : R .exhale) {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (hd₁ : ∀ γ, (Q₁.fam γ).Determinate) (hd₂ : ∀ γ, (Q₂.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q₂ (.exhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.exhale ε))) := by
  obtain ⟨x₁, i₁⟩ := h.proof_exhale_inv' hF hS hI hE hE'
  obtain ⟨x₂, i₂⟩ := i₁.proof_exhale_inv' hF hS hI hE hE'
  -- every state of `P` is `p₁ · (q₂ · g)`
  have key : ∀ γ w, w ∈ P.sat γ → ∃ (a : I.ty A) (b : I.ty B) (p q g v : LPart 𝔸 W T.Fml),
      p ∈ (liftA T Q₁).sat (γ, a) ∧ q ∈ (liftA T Q₂).sat (γ, b) ∧ Join p g v ∧ Join q v w := by
    intro γ w hw
    obtain ⟨a, p, f, hp, hj⟩ := x₁ γ w hw
    obtain ⟨b, q, g, hq, hj'⟩ := x₂ (γ, a) f ⟨p, w, hp, hw, hj⟩
    obtain ⟨v, hv₁, hv₂⟩ := join_assoc hj' (join_comm hj)
    exact ⟨a, b, p, q, g, v, hp, proof_mem_liftA_ren_wk_lift.1 hq, join_comm hv₁, hv₂⟩
  have hb : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.swap)
      (Assn.exhaled (Q₁.ren Ren.wk.lift) (Assn.exhaled Q₂ P)) (𝓔.wk (𝓔.wk ε))) := by
    refine .conseq (hS _ rfl) _ (i₂.proof_ren_swap_typing (hS _ rfl) hE hE') fun δ g hg => ?_
    obtain ⟨⟨γ, b⟩, a⟩ := δ
    obtain ⟨p, u, hp, ⟨q, w, hq, hw, hj₁⟩, hj₂⟩ := hg
    obtain ⟨v, hv₁, hv₂⟩ := join_assoc hj₂ (join_comm hj₁)
    show g ∈ (Assn.exhaled (Q₂.ren Ren.wk.lift) (Assn.exhaled Q₁ P)).sat
      (T.parts.renEnv Ren.swap ((γ, b), a))
    rw [Model.renEnv_swap]
    exact ⟨q, v, proof_mem_liftA_ren_wk_lift.2 hq, ⟨p, w, proof_mem_liftA_ren_wk_lift.1 hp, hw, hv₂⟩,
      join_comm hv₁⟩
  have h₁ := CDerOn.proof_exhale_sem hS hE hE' hx (Assn.determinate_ren_wk_lift hd₁) (fun δ u hu => by
    obtain ⟨γ, b⟩ := δ
    obtain ⟨q, w, hq, hw, hj⟩ := hu
    obtain ⟨a, b', p, q', g, v, hp, hq', hv₁, hv₂⟩ := key γ w hw
    have e : u = v := frame_eq_of_determinate (hd₂ γ) hq hq' hj hv₂
    exact ⟨a, p, g, proof_mem_liftA_ren_wk_lift.2 hp, e ▸ hv₁⟩) hb
  rw [CEffAlg.proof_wk_seq_exhale] at h₁
  exact CDerOn.proof_exhale_sem hS hE hE' hx hd₂ (fun γ w hw => by
    obtain ⟨a, b, p, q, g, v, hp, hq, hv₁, hv₂⟩ := key γ w hw
    exact ⟨b, q, v, hq, hv₂⟩) h₁

omit hF hS hI hE hE' in
theorem GenReg.proof_new_comm_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hx : R .exhale)
    (hn : R .new) (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: .base I.loc :: Γ) l .reg),
      t = .new (.exhale A (Q.ren Ren.wk.lift) r) → (∀ γ, (Q.fam γ).Determinate) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P
        (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.new ε))) := by
  induction h with
  | @rule Γ l μ μ₀ L L₀ t P P₀ ε ε₀ c hR hc hs hμ hL hP hle =>
    intro A Q r ht hd
    subst ht
    obtain ⟨ε₁, rfl, h₀⟩ := CStep.new_inv hc hs
    obtain ⟨x, i⟩ := h₀.proof_exhale_inv' hF hS hI hE hE'
    have hb : CDerOn Sg 𝓔 Ax R (.reg μ L₀.wk.wk (r.ren Ren.swap)
        ((Assn.exhaled Q P₀).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε₁))) := by
      refine .conseq (hS _ rfl) _ ((i.toMode_reg (hS _ rfl) hμ).proof_ren_swap_typing (hS _ rfl) hE hE')
        fun δ f hf => ?_
      obtain ⟨⟨γ, a⟩, n⟩ := δ
      obtain ⟨⟨q, w, hq, hw, hj⟩, hn⟩ := hf
      show f ∈ (Assn.exhaled (Q.ren Ren.wk.lift) (P₀.wk.and Assn.fresh)).sat
        (T.parts.renEnv Ren.swap ((γ, a), n))
      rw [Model.renEnv_swap]
      refine ⟨q, w, proof_mem_liftA_ren_wk_lift.2 hq, ⟨hw, ?_⟩, hj⟩
      have hn' : Disjoint (supp (𝔸 := 𝔸) n) (supp (γ, a)) := hn
      rw [supp_prod] at hn'
      exact (Finset.disjoint_union_right.1 hn').1
    have h₁ := CDerOn.new hn _ hb
    rw [CEffAlg.wk_seq_new] at h₁
    refine (CDerOn.proof_exhale_sem hS hE hE' hx hd (fun γ w hw => ?_) h₁).block_reg hS
      (Mode.Below.refl _) hL hP (𝓔.seq_mono (𝓔.le_refl _ _) (𝓔.seq_mono (𝓔.le_refl _ _)
        (𝓔.le_trans (CEffAlg.le_seq_right _ _ _) hle)))
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ)
    obtain ⟨a, q, f, hq, hj⟩ := x (γ, T.parts.ofName n) w ⟨hw, Finset.disjoint_of_subset_left
      (supp_ofName_subset n) (Finset.disjoint_singleton_left.2 hn)⟩
    exact ⟨a, q, f, proof_mem_liftA_ren_wk_lift.1 hq, hj⟩
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r ht hd
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ Q r ht hd) (ih₂ Q r ht hd)) hP
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A Q r ht hd
    subst ht
    have e₁ : (CTm.new (.exhale A (Q.ren Ren.wk.lift) r)).wk (A := Y)
        = .new (.exhale A ((Q.ren Ren.wk.lift).ren Ren.wk.lift) (r.ren Ren.wk.lift.lift)) := by
      show CTm.new (.exhale A ((Q.ren Ren.wk.lift).ren Ren.wk.lift.lift) _) = _
      rw [Assn.ren_ren, Assn.ren_ren, Ren.wk_lift_comm]
    have e₂ : (CTm.exhale A Q (.new (r.ren Ren.swap))).wk (A := Y)
        = .exhale A (Q.ren Ren.wk.lift) (.new ((r.ren Ren.wk.lift.lift).ren Ren.swap)) := by
      show CTm.exhale A _ (.new ((r.ren Ren.swap).ren Ren.wk.lift.lift)) = _
      rw [CTm.ren_ren, CTm.ren_ren, Ren.swap_wk_lift_lift]
    have h' := ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift.lift) e₁
      (Assn.determinate_ren_wk_lift hd)
    rw [← e₂, CEffAlg.wk_seq_new, CEffAlg.proof_wk_seq_exhale] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') hP
  | bot hP =>
    intro A Q r _ _
    exact .of_bot hS hP

end Laws

end Ref

end SSA
