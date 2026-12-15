module

public import Silmaril.SSA.MLIR.SQLite.Pure.Defs
public import Silmaril.SSA.MLIR.LLVM.Thms

public section

namespace Silmaril.MLIR.SQLite.Pure.Proofs

variable {w : Arith.Width} {src : LLVM.Syntax.Block [] w} {dst : Arith.Block [] w}

theorem check_sound (ok : check src dst = true) :
    src.run .nil = .ok (.ok (dst.denote .nil)) := by
  unfold check lower? at ok
  cases ha : src.admit with
  | error e => simp [Except.toOption, ha] at ok
  | ok b =>
    cases hl : b.toArith with
    | none => simp [Except.toOption, ha, hl] at ok
    | some a =>
      have bits : a.denote .nil = dst.denote .nil := by simpa [Except.toOption, ha, hl] using ok
      simp [Except.map, LLVM.Syntax.Block.run, ha, b.eval_eq_of_toArith a hl, bits]

end Silmaril.MLIR.SQLite.Pure.Proofs
