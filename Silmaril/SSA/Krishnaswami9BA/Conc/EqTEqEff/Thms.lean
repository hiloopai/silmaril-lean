module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section TEqRev

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **(T4) (c) for equality at a type**: the first of two regions equal at the type has the effect
clause of the second. -/
theorem CEffReg9BA.of_teq {δ : Fx} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (he : CEqReg9BA (EqSemD16.ofTEq T hE hI hW1) L r r' P)
    (h : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L r' P δ) :
    CEffReg9BA (EffSemD16.std hE hI hW1 hL) L r P δ :=
  CEffReg9BA.of_eq hW1 (keepsEff_ofTEqD16 hE hI hW1 hL) he h

end TEqRev

end Ref

end SSA
