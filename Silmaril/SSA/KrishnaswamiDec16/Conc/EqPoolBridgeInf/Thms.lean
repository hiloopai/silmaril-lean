module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyInf.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeInf.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (P7) at the postcondition of pools
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

* `poolBridgeTInf`: `PoolBridgeTInf T` holds, at the machine of a model whose actions are local:
  thread trees equal at a type make pools with the same divergences and the same infinite runs,
  through any number of thread nodes (`Machine.TEq.showsInfS`).
* `poolBridgeT`: `PoolBridgeT T` holds: thread trees equal at a type make pools that show the
  same (`Machine.TEq.equivS`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **(P7) for the infinite runs holds.** -/
theorem poolBridgeTInf (T : ThrModelD16 I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTInfD16 T :=
  fun h => h.showsInfS hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul

/-- **(P7) holds**: thread trees that are equal at a type make pools that show the same. -/
theorem poolBridgeTD16 (T : ThrModelD16 I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTD16 T :=
  fun h => h.equivS hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const

end Ref

end SSA
