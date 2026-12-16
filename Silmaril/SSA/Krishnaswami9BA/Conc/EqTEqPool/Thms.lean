module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqPool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqPool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {P : CAssnD16 T Γ}

/-- Two regions equal at a type are equal at the postcondition that has every result. -/
theorem TEqAt9BA.teq_univ {r r' : CTm9BA T Γ ξ l .reg} (h : TEqAt9BA L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  (h γ q hq D hD hqD).weaken subset_rfl (fun _ _ _ _ _ => trivial) fun _ _ _ => subset_rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **An equation that holds of equality at a type holds of the equality of pools.** -/
theorem CEqJ9BA.holds_pool_of_teq {j : CEqJ9BA T} (h : j.Holds (EqSemD16.ofTEq T hE hI hW1)) :
    j.Holds (EqSemD16.pool T hE hI hW1 hL) :=
  CEqJ9BA.proof_holds_pool_of_teq hE hI hW1 hL h

/-- **(P7) for regions.**  The pools of two regions equal at a type show the same, at each part
of the precondition. -/
theorem TEqAt9BA.poolEqAt {r r' : CTm9BA T Γ ξ l .reg} (h : TEqAt9BA L r r' P) : PoolEqAt9BA r r' P :=
  fun _ _ hq _ hD hqD =>
    have e := poolBridgeTD16 T hL hE hI hW1 (h.teq_univ hq hD hqD)
    ⟨e.1.shows, e.2.shows⟩

end Ref

end SSA
