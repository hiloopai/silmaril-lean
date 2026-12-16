module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawComm.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawGhost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawComm.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- `inhale-inhale`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_inhaleInhaleRev {L : LTyR T.parts Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hv : CValidRegRev L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) R)
    (hv' : CValidRegRev L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R) :
    PoolEqAt (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_inhaleInhaleRev hI hW1 r) hv hv'

/-- `exhale-exhale`.  Along frames the law needs that the part has both of what is exhaled.  The
validity of the left side gives it. -/
theorem poolEqAt_exhaleExhaleRev {L : LTyR T.parts Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate)
    (hv : CValidRegRev L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) R)
    (hv' : CValidRegRev L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R) :
    PoolEqAt (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_exhaleExhaleRev hE hI hW1 r hdP hdQ) hv hv'

/-- `new-commute`, with an action.  Along frames the law needs that the action does not fault from
the part.  The validity of the right side gives it. -/
theorem poolEqAt_newCommOpRev {L : LTyR T.parts Γ l} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg)
    (hv : CValidRegRev L (.new (.op f v.wk r)) R)
    (hv' : CValidRegRev L (.op f v (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommOpRev hE hI hW1 hL r) hv hv'

/-- `new-commute`, with `inhale`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newCommInhaleRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hv : CValidRegRev L (.new (.inhale A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidRegRev L (.inhale A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommInhaleRev hE hI hW1 r) hv hv'

/-- `new-commute`, with `exhale`.  Along frames the law needs that the part has what is exhaled.
The validity of the right side gives it. -/
theorem poolEqAt_newCommExhaleRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate)
    (hv : CValidRegRev L (.new (.exhale A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidRegRev L (.exhale A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommExhaleRev hE hI hW1 r hd) hv hv'

/-- `new-commute`, with `observe`.  Along frames the law needs that the part has what is observed.
The validity of the right side gives it. -/
theorem poolEqAt_newCommObserveRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional)
    (hv : CValidRegRev L (.new (.observe A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidRegRev L (.observe A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommObserveRev hE hI hW1 r hf) hv hv'

/-- `new-commute`, with `new`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newCommNewRev {L : LTyR T.parts Γ l} {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg)
    (hv : CValidRegRev L (.new (.new r)) R) (hv' : CValidRegRev L (.new (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommNewRev hE hI hW1 r) hv hv'

end Laws

end Ref

end SSA
