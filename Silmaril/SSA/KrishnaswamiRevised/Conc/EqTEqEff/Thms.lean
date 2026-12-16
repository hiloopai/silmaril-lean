module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEqPsi.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section TEqRev

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **Equality at a type keeps `ro`.** -/
theorem keepsEffAt_ofTEq_roRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  proof_keepsEffAt_ofTEq_roRev hE hI hW1 hL

/-- **Equality at a type keeps `det`.**  No thread generator has `det`. -/
theorem keepsEffAt_ofTEq_detRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  proof_keepsEffAt_ofTEq_detRev hE hI hW1 hL

/-- **Equality at a type keeps `nb`.** -/
theorem keepsEffAt_ofTEq_nbRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  proof_keepsEffAt_ofTEq_nbRev hE hI hW1 hL

/-- **(T4) (b) for equality at a type**: it keeps the predicates of effects. -/
theorem keepsEff_ofTEqRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEff (EffSem.std hE hI hW1 hL) :=
  proof_keepsEff_ofTEqRev hE hI hW1 hL

/-- **(T4) (c) for equality at a type**: the first of two regions equal at the type has the effect
clause of the second. -/
theorem CEffRegRev.of_teq {δ : Fx} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (he : CEqRegRev (EqSemRev.ofTEq T hE hI hW1) L r r' P)
    (h : CEffRegRev (EffSem.std hE hI hW1 hL) L r' P δ) :
    CEffRegRev (EffSem.std hE hI hW1 hL) L r P δ :=
  CEffRegRev.of_eq hW1 (keepsEff_ofTEqRev hE hI hW1 hL) he h

end TEqRev

end Ref

end SSA
