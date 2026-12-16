module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms

/-! Physical pre- and postconditions for Neel Krishnaswami's
atomic stage, *ssa-v2*, notes/concurrent/ra/cas.md §8.2 item 11. -/

@[expose] public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (Fam Fml : Type) [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- The pool starts with memory, no protocol shares and no thread resources. -/
def bare (m : Mem 𝔸) : APart 𝔸 Fam Fml := ((m, emp), emp)

variable {Fam Fml} {X : Type}

/-- Use Krishnaswami's subpart postcondition on memory with cells,
then hide the cells of the non-frame component. -/
def postRA (Q : Set (X × RA.View 𝔸 × APart 𝔸 Fam Fml)) : Set (X × RA.View 𝔸 × Mem 𝔸) :=
  {y | ∃ cells, (y.1, y.2.1, (y.2.2, cells)) ∈ plusR Q}

end Silmaril.SSA.AtomicStageAdequacy
