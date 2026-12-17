module

public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

@[expose] public section

namespace SSA.Vaa55df56

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg)
open _root_.SSA.V8360033b.Ref.CJudg (ValidT)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}

/-- Pool equations whose premises use total typing. The total relation is a parameter. -/
structure PoolTotLaws (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T)
    (Rt : Designated.Ref.SafeRel T) : Prop where
  /-- Discard a total read-only computation. -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    ValidT Rt (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔) → 𝓔.pred .ro ε₀ →
    (scRuns T).ValidReg L (.slet (.lam r.wk) c) P → (scRuns T).ValidReg L r P →
    PoolEqAtRuns (.slet (.lam r.wk) c) r P
  /-- Run a local, totally typed child first. -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    ValidT Rt (CJudg.reg .tot
      (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc : CJudg T 𝓔) →
    (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- Move the local, totally typed parent computation across the fork. -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → ValidT Rt (CJudg.reg .tot Ld d F εd : CJudg T 𝓔) →
    (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F) →
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

end Ref
end SSA.Vaa55df56
