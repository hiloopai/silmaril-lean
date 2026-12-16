module

public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SafetyNode.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace SafeRel

variable (R : SafeRel T)

variable {R} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem ValidReg.proof_op {f : S.EOp} {sp : SpecD16 I f} {fr : Prop} (ho : R.OpAt sp fr)
    (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ}
    {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : R.ValidReg L.wk r ((liftAD16 T (sp.postAt v.lg e)).star F.wk)) :
    R.ValidReg L (.op f v r) ((liftAD16 T (sp.preAt v.lg e)).star F) := fun γ =>
  ho v.lg e (r.funSupports_body γ) fun x _ => by
    have := hr (γ, x)
    rwa [at_wk_fun] at this

theorem ValidReg.proof_opFresh {f : S.EOp} {sp : SpecD16 I f} {fr : Prop} (ho : R.OpAt sp fr) (hf : fr)
    (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ}
    {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : R.ValidReg L.wk r (((liftAD16 T (sp.postAt v.lg e)).star F.wk).and AssnD16.fresh)) :
    R.ValidReg L (.op f v r) ((liftAD16 T (sp.preAt v.lg e)).star F) := fun γ =>
  ho v.lg e (r.funSupports_body γ) fun x hx ρ hρ D hD hK => by
    have := hr (γ, x) ρ ⟨hρ, hx hf⟩ D hD hK
    rwa [at_wk_fun] at this

theorem ValidReg.proof_observe (ho : R.Observe) {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : R.ValidReg L.wk r (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    R.ValidReg L (.observe A P r) ((liftAD16 T (P.subst e)).star F) := fun γ =>
  ho e (hfun γ) (r.funSupports_body γ) fun x => by
    have := hr (γ, x)
    rwa [at_wk_fun] at this

theorem ValidReg.proof_fork (hk : R.Fork) {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : R.ValidReg (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : R.ValidReg L.wk r ((handleD16 (.var .z) Q.wk).star F.wk)) :
    R.ValidReg L (.fork P Q c r) (P.assn.star F) := fun γ ρ hρ D hD hK => by
  have hs := supports_mono hD ((CTm9BA.fork P Q c r).supports_den γ)
  rw [CTm9BA.den_fork] at hs ⊢
  exact hk (hP γ) (hc γ) (fun a => by
    have := hr (γ, T.tidN.of a)
    rwa [at_wk_fun] at this) ρ hρ D hD hs hK

theorem ValidReg.proof_forkT (hk : R.ForkT) {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : R.ValidReg (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : R.ValidReg L.wk r ((handleD16 (.var .z) Q.wk).star F.wk)) :
    R.ValidReg L (.fork P Q c r) (P.assn.star F) := fun γ ρ hρ D hD hK => by
  have hs := supports_mono hD ((CTm9BA.fork P Q c r).supports_den γ)
  rw [CTm9BA.den_fork] at hs ⊢
  exact hk (hP γ) (hH γ) (hc γ) (fun a => by
    have := hr (γ, T.tidN.of a)
    rwa [at_wk_fun] at this) ρ hρ D hD hs hK

theorem ValidReg.proof_join (hj : R.Join) {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg}
    (hr : R.ValidReg L r (Q.assn.star F)) :
    R.ValidReg L (.join v r) ((handleD16 v.lg Q).star F) := fun γ ρ hρ D hD hK => by
  have hs := supports_mono hD ((CTm9BA.join v r).supports_den γ)
  rw [CTm9BA.den_join] at hs ⊢
  exact hj (hr γ) ρ hρ D hD hs hK

theorem ValidReg.proof_joinT (hj : R.JoinT) {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    (hb : Below Q.lv m O) (hr : R.ValidReg L r (((obsAD16 T Γ m O).star Q.assn).star F)) :
    R.ValidReg L (.join v r) (((obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F) :=
  fun γ ρ hρ D hD hK => by
    have hs := supports_mono hD ((CTm9BA.join v r).supports_den γ)
    rw [CTm9BA.den_join] at hs ⊢
    exact hj hb (hr γ) ρ hρ D hD hs hK

theorem ValidReg.proof_detach (hd : R.Detach) {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg}
    (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : R.ValidReg L r F) :
    R.ValidReg L (.detach v r) ((handleD16 v.lg Q).star F) := fun γ ρ hρ D hD hK => by
  have hs := supports_mono hD ((CTm9BA.detach v r).supports_den γ)
  rw [CTm9BA.den_detach] at hs ⊢
  exact hd (he γ) (hr γ) ρ hρ D hD hs hK

theorem ValidReg.proof_newlock {tot : Prop} (hn : R.Newlock tot) {Rf : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}
    (hR : ∀ γ, ((Rf.assn.star F).sat γ).Nonempty → Precise T.sem (Rf.at γ))
    (hH : tot → ∀ γ, ((Rf.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (Rf.at γ), NoHeld p)
    (hr : R.ValidReg L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) Rf.wk).star F.wk)) :
    R.ValidReg L (.newlock Rf r) (Rf.assn.star F) := fun γ ρ hρ D hD hK => by
  have hs := supports_mono hD ((CTm9BA.newlock Rf r).supports_den γ)
  rw [CTm9BA.den_newlock] at hs ⊢
  exact hn (hR γ) (fun ht => hH ht γ) (fun ℓ => by
    have := hr (γ, T.lckN.of ℓ)
    rwa [at_wk_fun] at this) ρ hρ D hD hs hK

theorem ValidReg.proof_acquire {tot : Prop} (ha : R.Acquire tot) {Rf : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} (hb : tot → Below Rf.lv m O)
    (hr : R.ValidReg L r ((((obsAD16 T Γ m (insert Rf.lv O)).star Rf.assn).star
      (heldAD16 x hx hx' v.lg Rf)).star F)) :
    R.ValidReg L (.acquire v r) (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg Rf)).star F) :=
  fun γ ρ hρ D hD hK => by
    have hs := supports_mono hD ((CTm9BA.acquire v r).supports_den γ)
    rw [CTm9BA.den_acquire] at hs ⊢
    exact ha hb (hr γ) ρ hρ D hD hs hK

theorem ValidReg.proof_release {tot : Prop} (hl : R.Release tot) {Rf : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} (hH : tot → ∀ γ, ∀ p ∈ T.sem (Rf.at γ), NoHeld p)
    (hr : R.ValidReg L r (((obsAD16 T Γ m (O.erase Rf.lv)).star (lockAD16 x hx hx' v.lg Rf)).star F)) :
    R.ValidReg L (.release v r)
      ((((obsAD16 T Γ m O).star Rf.assn).star (heldAD16 x hx hx' v.lg Rf)).star F) :=
  fun γ ρ hρ D hD hK => by
    have hs := supports_mono hD ((CTm9BA.release v r).supports_den γ)
    rw [CTm9BA.den_release] at hs ⊢
    exact hl (fun ht => hH ht γ) (hr γ) ρ hρ D hD hs hK

theorem ValidReg.proof_destroy (hd : R.Destroy) {Rf : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg}
    (hr : R.ValidReg L r (Rf.assn.star F)) :
    R.ValidReg L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v.lg Rf).star F) :=
  fun γ ρ hρ D hD hK => by
    have hs := supports_mono hD ((CTm9BA.destroy v r).supports_den γ)
    rw [CTm9BA.den_destroy] at hs ⊢
    exact hd (hr γ) ρ hρ D hD hs hK

end SafeRel

end Ref

end SSA
