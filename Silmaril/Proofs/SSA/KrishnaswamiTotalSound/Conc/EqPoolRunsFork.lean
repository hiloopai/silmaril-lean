module

public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.PoolLawGoals.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsFork.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

open SSA.Vaa55df56.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem poolLawRuns_forkFirst_ends (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CTotEnds c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    exact SSA.SC.Pool.EquivR.fork_first_runs hW1 (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
      (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) (forkFirst_ends hW1 P Q hΦ hent hct hq hD hqD) s1 s2

theorem poolLawRuns_forkPast_ends (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CTotEnds d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact SSA.SC.Pool.EquivR.fork_past_runs hW1 (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
        (CTm.den_local_reg hL hW1 d hd γ)
        (forkPast_ends hW1 P hdt hq hD hqD
          (V4b3f8f5b.Ref.precise_of_validRuns_fork hW1 hst s1)) s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hst s1.sup s2.sup,
        Pool.LeR.of_not_hasStart hst s2.sup s1.sup⟩

end Ref
end SSA.Vaa55df56.Proofs
