module

public import Silmaril.SSA.ParallelAudit.Untracked.Defs
import Silmaril.Proofs.SSA.ParallelAudit.Untracked

/-! New proof of **Neel Krishnaswami**'s unrestricted transfer example
in `lab-assertions-par.md` §8.7. The binder outlives the cell. -/

public section

namespace SSA.ParallelAudit.Untracked

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The path retains a binder although free restores the whole heap. -/
theorem temporary_exits {w : Heap 𝔸} {a : 𝔸} (h : a ∉ supp w) :
    (machine 𝔸).Exits (temporary 𝔸) w {a} Tick.tick w :=
  Proofs.temporary_exits h

/-- In every frame, the prefix agrees with the immediate return. -/
theorem temporary_agree :
    (machine 𝔸).Agree (temporary 𝔸) (Tree.ret Tick.tick) Set.univ :=
  Proofs.temporary_agree

/-- No reachable fault hides the extra exit. -/
theorem bind_not_faults (w : Heap 𝔸) :
    ¬ (machine 𝔸).Faults ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸)) w :=
  Proofs.bind_not_faults w

/-- Unrestricted take can recover the address, still bound by the prefix. -/
theorem bound_exit : ∃ a : 𝔸,
    (machine 𝔸).Exits ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸))
      Heap.empty {a} a (Heap.single a (.num 0)) :=
  Proofs.bound_exit

/-- Appending the same take distinguishes the two prefixes at the empty heap.
A direct take only gives free addresses. -/
theorem bind_out_ne :
    (machine 𝔸).out ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸)) Heap.empty ≠
    (machine 𝔸).out (Tree.op (claim 𝔸)) Heap.empty :=
  Proofs.bind_out_ne

/-- In particular this equivariant extension of the heap machine violates I8. -/
theorem not_noInvent : ¬ (machine 𝔸).NoInvent :=
  Proofs.not_noInvent

end SSA.ParallelAudit.Untracked
