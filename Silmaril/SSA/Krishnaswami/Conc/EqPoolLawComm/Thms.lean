module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawGhost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations, for pools: two steps in either order
(notes/concurrent/equations.md 4.8; theorems.md (L1))

`inhale-inhale`, `exhale-exhale` and the five cases of `new-commute`: the two regions are two
trees of the model that agree along frames, before one continuation (`agreeAt_inhaleInhale`, … of
`Conc/LawAgree.lean`, from the laws along frames of `Par/GhostAlongComm.lean`), read for pools by
the bridge (`AgreeAt.poolEqAt`).

Along frames `exhale-exhale` needs that the part has both of what is exhaled, and `new-commute`
needs that the other operation does not fault from the part.  The precondition of these rules is
any assertion, so the hypothesis is read off the safety of one of the two trees
(`Conc/LawAgree.lean`), which the validity of a side gives.  So the rules of equations.md need no
new premise for these laws.

* `poolEqAt_inhaleInhale`, `poolEqAt_exhaleExhale`, `poolEqAt_newCommOp`, `poolEqAt_newCommInhale`,
  `poolEqAt_newCommExhale`, `poolEqAt_newCommObserve`, `poolEqAt_newCommNew`.
-/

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
theorem poolEqAt_inhaleInhale {L : LTyR T.parts Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hv : CValidReg L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) R)
    (hv' : CValidReg L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R) :
    PoolEqAt (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_inhaleInhale hI hW1 r) hv hv'

/-- `exhale-exhale`.  Along frames the law needs that the part has both of what is exhaled.  The
validity of the left side gives it. -/
theorem poolEqAt_exhaleExhale {L : LTyR T.parts Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate)
    (hv : CValidReg L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) R)
    (hv' : CValidReg L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R) :
    PoolEqAt (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_exhaleExhale hE hI hW1 r hdP hdQ) hv hv'

/-- `new-commute`, with an action.  Along frames the law needs that the action does not fault from
the part.  The validity of the right side gives it. -/
theorem poolEqAt_newCommOp {L : LTyR T.parts Γ l} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg)
    (hv : CValidReg L (.new (.op f v.wk r)) R)
    (hv' : CValidReg L (.op f v (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommOp hE hI hW1 hL r) hv hv'

/-- `new-commute`, with `inhale`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newCommInhale {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hv : CValidReg L (.new (.inhale A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidReg L (.inhale A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommInhale hE hI hW1 r) hv hv'

/-- `new-commute`, with `exhale`.  Along frames the law needs that the part has what is exhaled.
The validity of the right side gives it. -/
theorem poolEqAt_newCommExhale {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate)
    (hv : CValidReg L (.new (.exhale A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidReg L (.exhale A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommExhale hE hI hW1 r hd) hv hv'

/-- `new-commute`, with `observe`.  Along frames the law needs that the part has what is observed.
The validity of the right side gives it. -/
theorem poolEqAt_newCommObserve {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional)
    (hv : CValidReg L (.new (.observe A (P.ren Ren.wk.lift) r)) R)
    (hv' : CValidReg L (.observe A P (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommObserve hE hI hW1 r hf) hv hv'

/-- `new-commute`, with `new`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newCommNew {L : LTyR T.parts Γ l} {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg)
    (hv : CValidReg L (.new (.new r)) R) (hv' : CValidReg L (.new (.new (r.ren Ren.swap))) R) :
    PoolEqAt (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newCommNew hE hI hW1 r) hv hv'

end Laws

end Ref

end SSA
