module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (P7) at the postcondition of pools, for the finite runs
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

`PoolBridgeT T` of `EqPoolLaw.lean` says that thread trees equal at a type make pools that show the
same.  Here is the part of it that holds for whole thread trees, through any number of thread
nodes:

* `PoolBridgeTFin T`: thread trees equal at a type make pools with the same ends and the same
  finite traces.  `poolBridgeTFin`: it holds, at the machine of a model whose actions are local
  (`Machine.TEq.showsFin`).
* `poolBridgeT_of_depth`: for trees of a bounded depth of thread nodes, `≈_T` gives `≃`, in the four
  clauses.
* `PoolBridgeTInf T`: thread trees equal at a type make pools with the same divergences and the
  same infinite runs.  It is not proved for trees of unbounded depth.
* `PoolBridgeT.of_inf`: `PoolBridgeT T` from `PoolBridgeTInf T`.  `PoolBridgeT.fin`, `PoolBridgeT.inf`:
  the converses.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- (P7) at the postcondition of pools, for the finite runs: thread trees that are equal at a type
make pools with the same ends and the same finite traces. -/
def PoolBridgeTFin (T : ThrModel I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEq T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c c' p ∧
        Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c' c p

/-- (P7) at the postcondition of pools, for the infinite runs: thread trees that are equal at a
type make pools with the same divergences and the same infinite runs. -/
def PoolBridgeTInf (T : ThrModel I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEq T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D c c' p

end Ref

end SSA
