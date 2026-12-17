module

public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.RunCong.Closed.TokenNames.Thms
public import Silmaril.SSA.Refinement.JointPosts.Thms
public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Examples

/-! Clients of (P5) and (P6) on two of Neel Krishnaswami's examples. -/

public section

namespace SSA.RunCong.Closed.Examples

open Nom SepAlg Pool Refinement
open scoped ProdAlg

section Heap

open NaturalOrder.N6

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- The standard N6 fork/join agrees with immediate return on all five
observations. Its hypothetical absent-cell read rules out any SafeD post. -/
theorem n6_equiv (hl : l ∈ D) :
    EquivRet M sem D (program l) (Tree.ret .unit) (Heap.single l (.num 0), emp) :=
  Proofs.equivRet hl

/-- In every compatible heap the only outcome of N6 is the unit exit,
with the original whole heap and no visible private name. -/
theorem n6_outPlus {f w : Heap A} (hj : Join (Heap.single l (.num 0)) f w) :
    (M).withSched.outPlus (run (St.init (program l).forget)) w =
      some {some (some (Res.mk ∅ (PUnit.unit, w)))} :=
  Proofs.outPlus hj

end Heap

open ClosedOutcomes.Examples
open Observations.Examples (sem)
attribute [local instance] tokens parts

/-- The existing waiting-child example refutes dropping I0 for
Krishnaswami's actual five-clause order and fault-masking outcome set. -/
theorem without_I0 (D : Finset ℕ) :
    LeRet machine sem D (parallel blocked.thrF) (parallel ⊥) emp ∧
      ¬ OutLe (machine.withSched.outPlus (run (St.init (parallel blocked.thrF).forget)) .absent)
        (machine.withSched.outPlus (run (St.init (parallel ⊥).forget)) .absent) :=
  Proofs.without_I0 D

end SSA.RunCong.Closed.Examples
