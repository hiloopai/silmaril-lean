module

public import Silmaril.SSA.HeapLocal.Predicate.Thms
public import Silmaril.SSA.HeapLocal.Allocation.Thms

/-! # Frame inspection, address reuse and overwrites, heap note §5.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA
variable {A : Type} [DecidableEq A]

def probe (l : A) : Prog (Heap A) Bool := fun w => {(w, decide (l ∈ w.dom))}

def allocate (A : Type) [DecidableEq A] : Prog (Heap A) A :=
  fun w => {p | p.2 ∉ w.dom ∧ p.1 = w.set p.2 (.num 0)}

def release (l : A) : Prog (Heap A) Unit :=
  fun w => {p | l ∈ w.dom ∧ p.1 = w.erase l}

def store (l : A) (n : ℕ) : Prog (Heap A) Unit :=
  fun w => {p | l ∈ w.dom ∧ p.1 = w.set l (.num n)}

end Silmaril.SSA.HeapLocal.Predicate
