module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.HeapMachine.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/HeapMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸]

open Heap

variable [Infinite 𝔸]

theorem mem_supp_ptFam (l : 𝔸) (n : ℕ) : l ∈ supp (𝔸 := 𝔸) (ptFam l n) :=
  proof_mem_supp_ptFam l n

/-- In the machine on heaps, `inhale (l ↦ n)` is not a local action: the state it adds may be
in another frame. -/
theorem inhale_not_local (l : 𝔸) (n : ℕ) :
    ¬ ((heapMachine 𝔸).withGhost (fun _ : Unit => Unit)).LocalAct
      ⟨.inr (.inhale ()), ptFam l n⟩ :=
  proof_inhale_not_local l n

end SSA
