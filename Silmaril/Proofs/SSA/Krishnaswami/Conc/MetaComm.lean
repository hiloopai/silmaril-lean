module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem Ren.proof_wk_lift_comm {A B C : S.Ty} :
    ((Ren.wk (Γ := Γ) (A := B)).lift (A := A)).comp (Ren.wk (A := C)).lift.lift
      = (Ren.wk (A := C)).lift.comp Ren.wk.lift := by
  funext D x
  cases x <;> rfl

theorem Ren.proof_swap_wk_lift_lift {A B C : S.Ty} :
    (Ren.swap (Γ := Γ) (A := A) (B := B)).comp (Ren.wk (A := C)).lift.lift
      = (Ren.wk (A := C)).lift.lift.comp Ren.swap := by
  funext D x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem CEffAlg.proof_wk_seq_inhale {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.inhale (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.inhale ε) := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_inhale]

theorem CEffAlg.proof_wk_seq_new {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.new (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.new ε) := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_new]

theorem Assn.Avail.proof_ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)} (h : Q.Avail) :
    (Q.ren (Ren.wk (A := Y)).lift).Avail := by
  rw [← Assn.substS_ofRen, ← Subst.lift_ofRen]
  exact h.substS _

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem CDerOn.proof_inhale_mode (hi : R .inhale) (hi' : R .inhaleTotal) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (hav : μ = .tot → Q.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P (𝓔.seq 𝓔.inhale ε)) := by
  cases μ with
  | part => exact .inhale hi h
  | tot => exact .inhaleTotal hi' (hav rfl) h

theorem GenReg.proof_inhale_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg), t = .inhale A Q r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r ht
    subst ht
    obtain ⟨ε₁, rfl, -, h₀⟩ := CStep.inhale_inv hc hs
    refine h₀.block_reg hS hμ hL.wk (fun γ _ ⟨q, f, hq, hf, hj⟩ => ⟨q, f, hq, hP γ.1 hf, hj⟩) ?_
    rw [Std.star_comm]
    exact 𝓔.le_frame _ (CEffAlg.le_wk (𝓔.le_trans (CEffAlg.le_seq_right _ _ _) hle))
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ Q r ht) (ih₂ Q r ht))
      fun γ _ ⟨q, f, hq, hf, hj⟩ =>
        (hP γ.1 hf).imp (fun h => ⟨q, f, hq, h, hj⟩) fun h => ⟨q, f, hq, h, hj⟩
  | ex _ hP ih =>
    intro A Q r ht
    subst ht
    refine .conseq (hS _ rfl) _
      (CDerOn.exReg_under (hS _ rfl) (hS _ rfl) hE hE' (ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift)
        rfl)) fun γ w ⟨q, f, hq, hf, hj⟩ => ?_
    obtain ⟨y, hy⟩ := hP γ.1 hf
    obtain ⟨γ, a⟩ := γ
    refine ⟨y, q, f, ⟨?_, hq.2⟩, hy, hj⟩
    show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), a))
    rw [I.renEnv_lift, I.renEnv_wk]
    exact hq.1
  | bot hP =>
    intro A Q r _
    exact .of_bot hS fun γ _ ⟨_, _, _, hf, _⟩ => (hP γ.1 hf).elim

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_inhale_inv' {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) :=
  GenReg.proof_inhale_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r rfl

theorem CDerOn.proof_inhale_inhale (hi : R .inhale) (hi' : R .inhaleTotal) {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (h₁ : μ = .tot → Q₁.Avail) (h₂ : μ = .tot → Q₂.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale B Q₂ (.inhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.inhale ε))) := by
  have hr := ((h.proof_inhale_inv' hS hI hE hE').proof_inhale_inv' hS hI hE hE').ren_typing (hS _ rfl) hE hE'
    trivial Ren.swap
  have hr' : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.swap)
      (((liftA T (Q₂.ren Ren.wk.lift)).star ((liftA T Q₁).star P.wk).wk).ren Ren.swap)
      (𝓔.wk (𝓔.wk ε))) := by
    have eL : (L.wk (A := B)).wk (A := A) = (L.wk (A := A)).wk.ren Ren.swap := by
      rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.ren_ren,
        LTyR.ren_ren, LTyR.ren_ren]
      rfl
    have eε : 𝓔.wk (A := A) (𝓔.wk (A := B) ε) = 𝓔.ren Ren.swap (𝓔.wk (𝓔.wk ε)) := by
      rw [𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.ren_ren, 𝓔.ren_ren, 𝓔.ren_ren]
      rfl
    rw [eL, eε]
    exact hr
  have hb : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.swap)
      ((liftA T (Q₁.ren Ren.wk.lift)).star ((liftA T Q₂).star P.wk).wk) (𝓔.wk (𝓔.wk ε))) := by
    refine .conseq (hS _ rfl) _ hr' fun δ w hw => ?_
    obtain ⟨⟨γ, b⟩, a⟩ := δ
    obtain ⟨p, u, hp, ⟨q, f, hq, hf, hj₁⟩, hj₂⟩ := hw
    obtain ⟨v, hv₁, hv₂⟩ := join_assoc hj₁ (join_comm hj₂)
    show w ∈ ((liftA T (Q₂.ren Ren.wk.lift)).star ((liftA T Q₁).star P.wk).wk).sat
      (T.parts.renEnv Ren.swap ((γ, b), a))
    rw [Model.renEnv_swap]
    refine ⟨q, v, ⟨?_, hq.2⟩, ⟨p, f, ⟨?_, hp.2⟩, hf, join_comm hv₁⟩, hv₂⟩
    · show q.1.1 ∈ Q₂.sat (I.renEnv Ren.wk.lift ((γ, a), b))
      rw [I.renEnv_lift, I.renEnv_wk]
      exact hq.1
    · have hp' : p.1.1 ∈ Q₁.sat (I.renEnv Ren.wk.lift ((γ, b), a)) := hp.1
      rw [I.renEnv_lift, I.renEnv_wk] at hp'
      exact hp'
  have hi₁ := CDerOn.proof_inhale_mode hi hi' (fun e => (h₁ e).proof_ren_wk_lift) hb
  rw [CEffAlg.proof_wk_seq_inhale] at hi₁
  exact CDerOn.proof_inhale_mode hi hi' h₂ hi₁

omit hS hI hE hE' in
theorem GenReg.proof_new_comm_inhale_aux (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hi : R .inhale) (hi' : R .inhaleTotal)
    (hn : R .new) (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: .base I.loc :: Γ) l .reg),
      t = .new (.inhale A (Q.ren Ren.wk.lift) r) → (μ = .tot → Q.Avail) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P
        (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.new ε))) := by
  induction h with
  | @rule Γ l μ μ₀ L L₀ t P P₀ ε ε₀ c hR hc hs hμ hL hP hle =>
    intro A Q r ht hav
    subst ht
    obtain ⟨ε₁, rfl, h₀⟩ := CStep.new_inv hc hs
    have hr := ((h₀.proof_inhale_inv' hS hI hE hE').toMode_reg (hS _ rfl) hμ).ren_typing (hS _ rfl)
      hE hE' trivial Ren.swap
    have hr' : CDerOn Sg 𝓔 Ax R (.reg μ L₀.wk.wk (r.ren Ren.swap)
        (((liftA T (Q.ren Ren.wk.lift)).star (P₀.wk.and Assn.fresh).wk).ren Ren.swap)
        (𝓔.wk (𝓔.wk ε₁))) := by
      have eL : (L₀.wk (A := A)).wk (A := .base I.loc)
          = (L₀.wk (A := .base I.loc)).wk.ren Ren.swap := by
        rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.ren_ren,
          LTyR.ren_ren, LTyR.ren_ren]
        rfl
      have eε : 𝓔.wk (A := .base I.loc) (𝓔.wk (A := A) ε₁)
          = 𝓔.ren Ren.swap (𝓔.wk (𝓔.wk ε₁)) := by
        rw [𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.ren_ren, 𝓔.ren_ren,
          𝓔.ren_ren]
        rfl
      rw [eL, eε]
      exact hr
    have hb : CDerOn Sg 𝓔 Ax R (.reg μ L₀.wk.wk (r.ren Ren.swap)
        (((liftA T Q).star P₀.wk).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε₁))) := by
      refine .conseq (hS _ rfl) _ hr' fun δ w hw => ?_
      obtain ⟨⟨γ, a⟩, n⟩ := δ
      obtain ⟨⟨q, f, hq, hf, hj⟩, hn⟩ := hw
      show w ∈ ((liftA T (Q.ren Ren.wk.lift)).star (P₀.wk.and Assn.fresh).wk).sat
        (T.parts.renEnv Ren.swap ((γ, a), n))
      rw [Model.renEnv_swap]
      refine ⟨q, f, ⟨?_, hq.2⟩, ⟨hf, ?_⟩, hj⟩
      · show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, n), a))
        rw [I.renEnv_lift, I.renEnv_wk]
        exact hq.1
      · have hn' : Disjoint (supp (𝔸 := 𝔸) n) (supp (γ, a)) := hn
        rw [supp_prod] at hn'
        exact (Finset.disjoint_union_right.1 hn').1
    have h₁ := CDerOn.new hn _ hb
    rw [CEffAlg.proof_wk_seq_new] at h₁
    exact (CDerOn.proof_inhale_mode hi hi' hav h₁).block_reg hS (Mode.Below.refl _) hL hP
      (𝓔.seq_mono (𝓔.le_refl _ _) (𝓔.seq_mono (𝓔.le_refl _ _)
        (𝓔.le_trans (CEffAlg.le_seq_right _ _ _) hle)))
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r ht hav
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ Q r ht hav) (ih₂ Q r ht hav)) hP
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A Q r ht hav
    subst ht
    have e₁ : (CTm.new (.inhale A (Q.ren Ren.wk.lift) r)).wk (A := Y)
        = .new (.inhale A ((Q.ren Ren.wk.lift).ren Ren.wk.lift) (r.ren Ren.wk.lift.lift)) := by
      show CTm.new (.inhale A ((Q.ren Ren.wk.lift).ren Ren.wk.lift.lift) _) = _
      rw [Assn.ren_ren, Assn.ren_ren, Ren.proof_wk_lift_comm]
    have e₂ : (CTm.inhale A Q (.new (r.ren Ren.swap))).wk (A := Y)
        = .inhale A (Q.ren Ren.wk.lift) (.new ((r.ren Ren.wk.lift.lift).ren Ren.swap)) := by
      show CTm.inhale A _ (.new ((r.ren Ren.swap).ren Ren.wk.lift.lift)) = _
      rw [CTm.ren_ren, CTm.ren_ren, Ren.proof_swap_wk_lift_lift]
    have h' := ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift.lift) e₁ fun e => (hav e).proof_ren_wk_lift
    rw [← e₂, CEffAlg.proof_wk_seq_new, CEffAlg.proof_wk_seq_inhale] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') hP
  | bot hP =>
    intro A Q r _ _
    exact .of_bot hS hP

end Laws

end Ref

end SSA
