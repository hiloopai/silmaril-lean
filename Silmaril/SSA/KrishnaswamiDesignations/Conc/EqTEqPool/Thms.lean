module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolBridgeInf.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqPool.lean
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
  {P : CAssn T Γ}

/-- Two regions equal at a type are equal at the postcondition that has every result. -/
theorem _root_.SSA.Designated.SC.TEqAt.teq_univ {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  (h γ q hq D hD hqD).weaken subset_rfl (fun _ _ _ _ _ => trivial) fun _ _ _ => subset_rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7), at each postcondition.**  Two trees equal at a type, at postconditions that are
monotone in the names known, are equal as pools: both are safe, and their pools show the same. -/
theorem _root_.SSA.Designated.SC.TEqMono.poolRel {X : Type} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c c' p) : PoolRel T Q Sp D c c' p :=
  _root_.SSA.Designated.SC.TEqMono.proof_poolRel hE hI hW1 hL h

/-- **An equation that holds of equality at a type holds of the equality of pools.** -/
theorem CEqJ.holds_pool_of_teq {j : CEqJ T} (h : j.Holds (EqSem.ofTEq T hE hI hW1)) :
    j.Holds (EqSem.pool T hE hI hW1 hL) :=
  CEqJ.proof_holds_pool_of_teq hE hI hW1 hL h

/-- **(P7) for regions.**  The pools of two regions equal at a type show the same, at each part
of the precondition. -/
theorem _root_.SSA.Designated.SC.TEqAt.poolEqAt {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) : PoolEqAt r r'
    P :=
  fun _ _ hq _ hD hqD =>
    have e := poolBridgeT T hL hE hI hW1 (h.teq_univ hq hD hqD)
    ⟨e.1.shows, e.2.shows⟩

end Ref

end SSA.Designated
