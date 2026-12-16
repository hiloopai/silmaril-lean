module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms

/-! # A fresh handle across a sequencing boundary

A Silmaril example for Neel Krishnaswami's standard *ssa-v2* model.
The child can stop before or after the parent detaches it.
-/

@[expose] public section
noncomputable section

namespace SSA.Refinement.RunBind.Example

open SepAlg Pool
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

abbrev Code := Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R A
abbrev Owned := Part A (Heap A) (Std.Fml A)
abbrev emptyFormula : Std.Fml A := ⟨.emp, 0⟩

def spawn : Code A :=
  Tree.node ⟨.inr .fork, (emptyFormula A, emptyFormula A)⟩
    (Sum.elim Tree.ret (fun _ => Tree.node ⟨.inr .stop, .unit⟩ (fun _ => ⊥)))

def finish (a : A) : Code A :=
  Tree.node ⟨.inr .detach, a⟩ (fun _ => Tree.ret a)

def program : Code A := Tree.bind (spawn A) (finish A)

/-- The intermediate result is a thread id together with its handle. -/
def handles : Set (A × Owned A) := {z | z.2 = hdl (Heap A) z.1 (emptyFormula A)}

/-- After detachment the caller has no remaining resource. -/
def returns (names : Set A) : Set (A × Owned A) := {z | z.1 ∈ names ∧ z.2 = emp}

abbrev observer := Pool.Env.still A (emp : Owned A)
abbrev initial (t : A) := Cfg.one Tbl.nil t (program A) (emp : Owned A) none

end SSA.Refinement.RunBind.Example
