module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawPeak.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawPeak.lean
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

/-- `havoc-absorb`.  Along frames the law needs that the part has something of `Q'` and that `Q'` is
determinate.  The validity of the left side gives both. -/
theorem poolEqAt_havocAbsorbRev (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hv : CValidRegRev L (CTm.havoc Q' (CTm.havoc Q r)) R) (hv' : CValidRegRev L (CTm.havoc Q r) R) :
    PoolEqAt (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_havocAbsorbRev hE hI hW1 hW2 r hQQ hd) hv hv'

/-- `havoc-idem`.  Along frames the law needs that the part has something of `Q`.  The validity of
the left side gives it. -/
theorem poolEqAt_havocIdemRev (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {Q : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hv : CValidRegRev L (CTm.havoc Q (CTm.havoc Q r)) R) (hv' : CValidRegRev L (CTm.havoc Q r) R) :
    PoolEqAt (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_havocIdemRev hE hI hW1 hW2 r hd) hv hv'

/-- `inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem poolEqAt_inhaleExhaleRev (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (hv : CValidRegRev L (.inhale A P (.exhale .unit P.wk r.wk.wk)) F) (hv' : CValidRegRev L r F) :
    PoolEqAt (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_inhaleExhaleRev hW1 hW2 r hav hd) hv hv'

/-- `new-inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem poolEqAt_newInhaleExhaleRev (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (hv : CValidRegRev L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) F)
    (hv' : CValidRegRev L r F) :
    PoolEqAt (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newInhaleExhaleRev hW1 hW2 r hav hd) hv hv'

/-- `new-inhale`. -/
theorem poolEqAt_newInhaleRev
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) (hv : CValidRegRev L (.new r) P)
    (hv' : CValidRegRev L (.inhale (.base I.loc) Assn.emp r) P) :
    PoolEqAt (.new r) (.inhale (.base I.loc) Assn.emp r) P :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newInhaleRev hW1 r hsurj) hv hv'

end Laws

end Ref

end SSA
