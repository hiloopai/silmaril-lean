module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoalsR.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_poolLaw_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    Designated.SC.PoolEqAtR (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    have e := SSA.Pool.EquivR.fork_first hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) (forkFirst_tot hW1 P Q hΦ hent hct hq hD hqD)
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

theorem proof_poolLaw_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).ValidSeg Es)
    (hv : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    Designated.SC.PoolEqAtR (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    have hPr := ((safeD_univ s1).unfold.fork (P.at γ) (Q.at γ) _ rfl).1
    have e := SSA.Pool.EquivR.fork_past hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
      (CTm.den_local_reg hL hW1 d hd γ) (forkPast_tot hW1 P hdt hq hD hqD hPr)
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

theorem proof_poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLaws T Es 𝓔 where
  forkJoin P Q c r hc := Designated.Ref.poolLawR_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := Designated.Ref.poolLawR_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := Designated.Ref.poolLawR_joinJoin hE hW1 a b r
  detachFork a P Q c r := Designated.Ref.poolLawR_detachFork hE hW1 a P Q c r
  detachJoin a b r := Designated.Ref.poolLawR_detachJoin hE hW1 a b r
  detachDetach a b r := Designated.Ref.poolLawR_detachDetach hE hW1 a b r
  detachNewlock a R r := Designated.Ref.poolLawR_detachNewlock hE hW1 a R r
  detachAcquire a ℓ r := Designated.Ref.poolLawR_detachAcquire hE hW1 a ℓ r
  detachRelease a ℓ r := Designated.Ref.poolLawR_detachRelease hE hW1 a ℓ r
  detachDestroy a ℓ r := Designated.Ref.poolLawR_detachDestroy hE hW1 a ℓ r
  newlockDestroy R r := Designated.Ref.poolLawR_newlockDestroy hE hW1 R r
  acquireRelease R v r hv hv' := Designated.Ref.poolLawR_acquireRelease hE hW1 R v r hv hv'
  forkFirst := proof_poolLaw_forkFirst hE hI hW1 hL hnb
  forkPast := proof_poolLaw_forkPast hE hI hW1 hL hnb

end Ref

end SSA.Vff77e904
