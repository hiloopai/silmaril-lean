module

public import Silmaril.SSA.MLIR.SQLite.Pure.Defs
public import Silmaril.SSA.MLIR.LLVM.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.Pure.Check

public section

namespace Silmaril.MLIR.SQLite.Pure

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {w : Arith.Width} {src : LLVM.Syntax.Block [] w} {dst : Arith.Block [] w}

/-- Acceptance proves admission, absence of immediate UB and exact result. -/
theorem check_sound (ok : check src dst = true) :
    src.run .nil = .ok (.ok (dst.denote .nil)) :=
  Proofs.check_sound ok

/-- The original and rewritten arithmetic blocks have exactly the same
finite LambdaSSA observations, including the exit label. -/
theorem check_ssa (ok : check src dst = true) {b : Arith.Block [] w}
    (lowered : lower? src = some b) (label : Nat) (out : Value Arith.Atom) :
    Eval Arith.instr Arith.Env.nil.toLambdaSSA b.toLambdaSSA () label out () ↔
    Eval Arith.instr Arith.Env.nil.toLambdaSSA dst.toLambdaSSA () label out () := by
  have bits : b.denote .nil = dst.denote .nil := by simpa [check, lowered] using ok
  rw [b.toLambdaSSA_eval_iff, dst.toLambdaSSA_eval_iff, bits]

theorem version_checked : check version (literal 3054001) = true := by decide +kernel

theorem version_run : version.run .nil = .ok (.ok 3054001) :=
  check_sound version_checked

theorem reject_wrong_version : check version (literal 3054000) = false := by decide +kernel

theorem reject_dead_poison :
    check (.letOp (v := i32) .poison (.letOp (.constant 3054001) (.ret .here)))
      (literal (w := i32) 3054001) = false := by decide +kernel

end Silmaril.MLIR.SQLite.Pure
