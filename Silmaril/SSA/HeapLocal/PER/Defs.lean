module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/-! # Separating convolution of heap-indexed relations, heap note §6 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.PER

open _root_.SSA
variable {A U V : Type} [DecidableEq A]

def convolution (R : Heap A → U → U → Prop) (S : Heap A → V → V → Prop)
    (h : Heap A) (p q : U × V) : Prop :=
  h ∈ SepAlg.star {u | R u p.1 q.1} {v | S v p.2 q.2}

/-- The empty heap identifies 0 with 1. A nonempty heap identifies 1 with 2. -/
def partition (h : Heap A) (x y : ℕ) : Prop :=
  let i := if h.dom = ∅ then 2 else 0
  x = i ↔ y = i

def trivialRel (_ : Heap A) (x y : Unit) : Prop := x = y

theorem partition_equiv (h : Heap A) : Equivalence (partition h) :=
  ⟨fun _ => Iff.rfl, fun e => e.symm, fun e d => e.trans d⟩

omit [DecidableEq A] in
theorem trivial_equiv (h : Heap A) : Equivalence (trivialRel h) :=
  ⟨fun _ => rfl, fun e => e.symm, fun e d => e.trans d⟩

theorem partition_rename (π : Nom.FinPerm A) (h : Heap A) (x y : ℕ) :
    partition (π • h) x y ↔ partition h x y := by simp [partition]

end Silmaril.SSA.HeapLocal.PER
