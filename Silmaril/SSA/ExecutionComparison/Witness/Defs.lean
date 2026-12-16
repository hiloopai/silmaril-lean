module

public import Silmaril.SSA.ExecutionComparison.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

/-! Heap test from Neel Krishnaswami's theory §4.6. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ExecutionComparison.Witness

abbrev W := Heap ℕ
abbrev T := Tree (heapSig ℕ).R Bool

/-- The two Boolean answers stand for the two unit exits. -/
def isZero : Val ℕ → Bool
  | .num n => n == 0
  | .name _ => false

noncomputable section

abbrev M := heapMachine ℕ
def read (l : ℕ) : T := Tree.bind (Tree.op (R := (heapSig ℕ).R) ⟨.read,l⟩) (fun x => Tree.ret (isZero x))
def cell (l n : ℕ) : Set W := {Heap.single l (.num n)}

/-- The identity word admits just a leaf. Include bottom, even in partial mode. -/
def leaf : Option Bool → T
  | none => ⊥
  | some b => Tree.ret b

end
end SSA.ExecutionComparison.Witness
