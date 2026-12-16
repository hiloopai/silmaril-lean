module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Shift

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift

open Silmaril.SSA.RangeCSL
open _root_.SSA.Ref _root_.SSA.SepAlg
open scoped _root_.SSA.ProdAlg

theorem shift (n : BitVec 64) (old : Nat → BitVec 8) :
    let s := input old
    let u := endpoint (port n) (call n) s
    Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval
      (Bulk.SSA.instr (Bulk.attach .all (Bulk.SC.base Unit) (port n)) ()
        (fun (_ : Empty) _ _ _ _ => False))
      (regs n) (Bulk.SSA.lower move 0 1 2) s (Bulk.SSA.result 1) u ∧
    Bulk.SC.execution () (call n) s u ∧
    ∀ x, u x = if In 1 n.toNat x then some (old (x-1)) else some (old x) :=
  Proofs.shift n old

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift
