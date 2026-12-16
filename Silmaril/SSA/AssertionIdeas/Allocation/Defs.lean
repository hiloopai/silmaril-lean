module

public import Silmaril.SSA.AssertionIdeas.Language.Thms
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-! # An allocation example for Target B (§6.6) -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Allocation

open AssertionPowerset CategoryTheory
open _root_.SSA (Reg Ctx)

/-- Addresses and values are natural numbers. The pure instruction
can take the predecessor of an address. -/
abbrev data : HeapTheory.Data where
  Base := Unit
  loc := ()
  val := ()
  base _ := Nat
  POp := Unit
  src _ := .base ()
  trg _ := .base ()
  pop _ := ↾Nat.pred

abbrev ctx : Ctx data.sig := [.base ()]
abbrev result : data.sig.LTy := .arr (.base ())

/-- Allocate the input, free the fresh cell and return its address
or its predecessor. Both programs use only the fixed heap operations. -/
def sample (pred : Bool) : Reg data.sig ctx result :=
  .op .alloc (.var .z) (.op .free (.var .z)
    (.app .stoup (if pred then .pop () (.var (.s .z)) else .var (.s .z))))

def pre : data.spec.Refine ctx .reg := fun _ _ => {Heap.empty}

def post : data.spec.Refine ctx (.lab result) := fun _ _ => {Heap.empty}

end Silmaril.SSA.AssertionIdeas.Allocation
