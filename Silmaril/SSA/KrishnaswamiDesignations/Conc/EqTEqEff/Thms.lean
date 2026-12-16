module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqEff.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

section TEq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **Equality at a type keeps `ro`.** -/
theorem keepsEffAt_ofTEq_ro :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  proof_keepsEffAt_ofTEq_ro hE hI hW1 hL

/-- **Equality at a type keeps `det`.**  No thread generator has `det`. -/
theorem keepsEffAt_ofTEq_det :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  proof_keepsEffAt_ofTEq_det hE hI hW1 hL

/-- **Equality at a type keeps `nb`.** -/
theorem keepsEffAt_ofTEq_nb :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  proof_keepsEffAt_ofTEq_nb hE hI hW1 hL

/-- **(T4) (b) for equality at a type**: it keeps the predicates of effects. -/
theorem keepsEff_ofTEq :
    (EqSem.ofTEq T hE hI hW1).KeepsEff (EffSem.std hE hI hW1 hL) :=
  proof_keepsEff_ofTEq hE hI hW1 hL

/-- **(T4) (c) for equality at a type**: the first of two regions equal at the type has the effect
clause of the second. -/
theorem _root_.SSA.Designated.SC.CEffReg.of_teq {δ : Fx} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (he : CEqReg (EqSem.ofTEq T hE hI hW1) L r r' P)
    (h : CEffReg (EffSem.std hE hI hW1 hL) L r' P δ) :
    CEffReg (EffSem.std hE hI hW1 hL) L r P δ :=
  CEffReg.of_eq hW1 (keepsEff_ofTEq hE hI hW1 hL) he h

end TEq

end Ref

end SSA.Designated
