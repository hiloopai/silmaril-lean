module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Par.Take.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-par.md` §8.7.
A test of sequencing on his heap model extended with unrestricted
`take`. The family has a zero cell at the returned address. -/

@[expose] public section

namespace SSA.ParallelAudit.Untracked

open Nom
open scoped Pointwise

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

abbrev sig := takeSig 𝔸 (heapSig 𝔸) (fun _ : Unit => 𝔸) (Heap 𝔸)

noncomputable abbrev machine := (heapMachine 𝔸).withTake (fun _ : Unit => 𝔸)

def zeroCell : Fam 𝔸 𝔸 (Heap 𝔸) where
  sat a := {Heap.single a (.num 0)}
  fs := ⟨∅, fun π _ a => by
    change π • ({Heap.single a (.num 0)} : Set (Heap 𝔸)) = _
    rw [Set.smul_set_singleton, Heap.smul_single]; rfl⟩

abbrev claim : (sig 𝔸).Act := ⟨.inr (), zeroCell 𝔸⟩
abbrev alloc : (sig 𝔸).Act := ⟨.inl .alloc, Val.num 0⟩
abbrev free (a : 𝔸) : (sig 𝔸).Act := ⟨.inl .free, a⟩

/-- The private address disappears from the heap and the reply. -/
noncomputable def temporary : Tree (sig 𝔸).R Tick :=
  (Tree.op (alloc 𝔸)).bind fun a => Tree.op (free 𝔸 a)

end SSA.ParallelAudit.Untracked
