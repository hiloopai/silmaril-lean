module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffInst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section TEqRev

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **Equality at a type keeps `ro`.** -/
theorem keepsEffAt_ofTEq_roD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .ro :=
  proof_keepsEffAt_ofTEq_roD16 hE hI hW1 hL

/-- **Equality at a type keeps `det`.**  No thread generator has `det`. -/
theorem keepsEffAt_ofTEq_detD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .det :=
  proof_keepsEffAt_ofTEq_detD16 hE hI hW1 hL

/-- **Equality at a type keeps `nb`.** -/
theorem keepsEffAt_ofTEq_nbD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .nb :=
  proof_keepsEffAt_ofTEq_nbD16 hE hI hW1 hL

/-- **(T4) (b) for equality at a type**: it keeps the predicates of effects. -/
theorem keepsEff_ofTEqD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEff (EffSemD16.std hE hI hW1 hL) :=
  proof_keepsEff_ofTEqD16 hE hI hW1 hL

/-- **(T4) (c) for equality at a type**: the first of two regions equal at the type has the effect
clause of the second. -/
theorem CEffRegD16.of_teq {δ : Fx} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (he : CEqRegD16 (EqSemD16.ofTEq T hE hI hW1) L r r' P)
    (h : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L r' P δ) :
    CEffRegD16 (EffSemD16.std hE hI hW1 hL) L r P δ :=
  CEffRegD16.of_eq hW1 (keepsEff_ofTEqD16 hE hI hW1 hL) he h

end TEqRev

end Ref

end SSA
