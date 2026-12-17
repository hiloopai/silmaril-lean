module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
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

theorem proof_forkFirst_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ} (P Q : FmlIn T Γ)
    {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ} (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O :=
  V4b3f8f5b.Ref.forkFirst_totT hW1 P Q hΦ hent hct.1 hq hD hqD

theorem proof_poolLawS_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    Designated.SC.PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    have e := SSA.Pool.EquivSRev.fork_first hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) (proof_forkFirst_tot hW1 P Q hΦ hent hct hq hD hqD)
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_forkPast_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {A : S.Ty} (P : FmlIn T Γ)
    {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
    (hdt : (CJudg.reg .tot Ld d F εd).ValidSeg Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D)
    (hPr : ∀ (p pc pc' : Part 𝔸 W T.Fml), pc ∈ T.sem (P.at γ) → pc' ∈ T.sem (P.at γ) →
      (∃ f, Join f pc p) → (∃ f, Join f pc' p) → pc = pc') :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O :=
  V4b3f8f5b.Ref.forkPast_totT hW1 P hdt.1 hq hD hqD hPr

theorem proof_poolLawS_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).ValidSeg Es)
    (hv : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    Designated.SC.PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    have hPr := ((safeD_univ s1).unfold.fork (P.at γ) (Q.at γ) _ rfl).1
    have e := SSA.Pool.EquivSRev.fork_past hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (CTm.den_local_reg hL hW1 d hd γ)
      (proof_forkPast_tot hW1 P hdt hq hD hqD hPr) (safeD_univ s1) (safeD_univ s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolThreadLawsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLawsS T Es 𝓔 where
  forkJoin P Q c r hc := Designated.Ref.poolLaw_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := Designated.Ref.poolLaw_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := Designated.Ref.poolLaw_joinJoin a b r
  detachFork a P Q c r := Designated.Ref.poolLaw_detachFork a P Q c r
  detachJoin a b r := Designated.Ref.poolLaw_detachJoin a b r
  detachDetach a b r := Designated.Ref.poolLaw_detachDetach a b r
  detachNewlock a R r := Designated.Ref.poolLaw_detachNewlock a R r
  detachAcquire a ℓ r := Designated.Ref.poolLaw_detachAcquire a ℓ r
  detachRelease a ℓ r := Designated.Ref.poolLaw_detachRelease a ℓ r
  detachDestroy a ℓ r := Designated.Ref.poolLaw_detachDestroy a ℓ r
  newlockDestroy R r := Designated.Ref.poolLaw_newlockDestroy hE hW1 R r
  acquireRelease R v r hv hv' := Designated.Ref.poolLaw_acquireRelease hE hW1 R v r hv hv'
  forkFirst := proof_poolLawS_forkFirst hE hI hW1 hL
  forkPast := proof_poolLawS_forkPast hE hI hW1 hL

end Ref

end SSA.Vff77e904
