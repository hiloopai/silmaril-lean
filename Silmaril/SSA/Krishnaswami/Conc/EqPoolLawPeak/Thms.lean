module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawPeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations, for pools: what is inhaled and exhaled at once, `havoc`, `new-inhale`
(notes/concurrent/equations.md 4.8; theorems.md (L1))

The two regions are two trees of the model that agree along frames, before one continuation
(`agreeAt_havocAbsorb`, … of `Conc/LawAgree.lean`, from the laws along frames of
`Par/GhostAlongPeak.lean`, `GhostAlongHavoc.lean`, `GhostAlongNew.lean`), read for pools by the
bridge (`AgreeAt.poolEqAt`).

* `poolEqAt_inhaleExhale`, `poolEqAt_newInhaleExhale`: the premises of the rules, availability and
  precision, are what the laws along frames ask.
* `poolEqAt_havocAbsorb`, `poolEqAt_havocIdem`: along frames the laws need that the part has what is
  exhaled first, and that both formulas are determinate.  The safety of the left tree gives both
  (`Conc/LawAgree.lean`), and the validity of the left side gives that.  These laws need (W2).
* `poolEqAt_newInhale`: nothing is asked of the part.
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

/-- `havoc-absorb`.  Along frames the law needs that the part has something of `Q'` and that `Q'` is
determinate.  The validity of the left side gives both. -/
theorem poolEqAt_havocAbsorb (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hv : CValidReg L (CTm.havoc Q' (CTm.havoc Q r)) R) (hv' : CValidReg L (CTm.havoc Q r) R) :
    PoolEqAt (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_havocAbsorb hE hI hW1 hW2 r hQQ hd) hv hv'

/-- `havoc-idem`.  Along frames the law needs that the part has something of `Q`.  The validity of
the left side gives it. -/
theorem poolEqAt_havocIdem (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {Q : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hv : CValidReg L (CTm.havoc Q (CTm.havoc Q r)) R) (hv' : CValidReg L (CTm.havoc Q r) R) :
    PoolEqAt (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_havocIdem hE hI hW1 hW2 r hd) hv hv'

/-- `inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem poolEqAt_inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (hv : CValidReg L (.inhale A P (.exhale .unit P.wk r.wk.wk)) F) (hv' : CValidReg L r F) :
    PoolEqAt (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_inhaleExhale hW1 hW2 r hav hd) hv hv'

/-- `new-inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem poolEqAt_newInhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (hv : CValidReg L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) F)
    (hv' : CValidReg L r F) :
    PoolEqAt (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newInhaleExhale hW1 hW2 r hav hd) hv hv'

/-- `new-inhale`. -/
theorem poolEqAt_newInhale
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) (hv : CValidReg L (.new r) P)
    (hv' : CValidReg L (.inhale (.base I.loc) Assn.emp r) P) :
    PoolEqAt (.new r) (.inhale (.base I.loc) Assn.emp r) P :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newInhale hW1 r hsurj) hv hv'

end Laws

end Ref

end SSA
