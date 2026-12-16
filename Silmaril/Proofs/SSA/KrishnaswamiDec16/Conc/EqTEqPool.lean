module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeInf.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqPool.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {P : CAssnD16 T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem TEqMonoD16.proof_poolRel {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMonoD16 T Q Sp D c c' p) : PoolRelD16 T Q Sp D c c' p :=
  ⟨h.safe, h.symm.safe,
    h.2.2.equivS hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
      T.sem_smul h.1 h.2.1⟩

theorem CEqJD16.proof_holds_pool_of_teq {j : CEqJD16 T} (h : j.Holds (EqSemD16.ofTEq T hE hI hW1)) :
    j.Holds (EqSemD16.pool T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    exact fun γ q hq D hD hqD => TEqMonoD16.proof_poolRel hE hI hW1 hL (h γ q hq D hD hqD)
  | lab L t t' M =>
    exact fun γ e q hq D hD hqD => TEqMonoD16.proof_poolRel hE hI hW1 hL (h γ e q hq D hD hqD)

end Ref

end SSA
