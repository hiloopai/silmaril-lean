module

public import Silmaril.SSA.SQLite.LLVMLifting.Tagged.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms

/-! # Comparing defined LLVM results with ordered MLIR executions

MLIR has an extra option for control-flow fuel. Packing a successful
LLVM result always supplies a completed MLIR return.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Tagged

open SQLite.CallsABI (Model)
open SQLite.CallsABI.Nominal (Val)
open SimpleProfiles (Span Grants Heap Tree memory)
open Silmaril.MLIR.SQLite (run strLength fileSize mutexEnter)

/-- Keep rejection, all 32 return bits and the entire post-heap. -/
def packMem (result : Option (BitVec 32 × Heap)) :
    Option (Option (MLIR.Arith.Env [MLIR.SQLite.i32]) × Heap) :=
  result.map fun (v, h) => (some (.cons v .nil), h)

private theorem run_pack (p : Tree memory (BitVec 32)) (g : Grants) (h : Heap) :
    (p.bind (fun v => .done (some (MLIR.Arith.Env.cons (w := MLIR.SQLite.i32) v .nil)))).runMem g h =
      packMem (p.runMem g h) := by
  rw [SimpleProfiles.runMem_bind]
  cases p.runMem g h <;> rfl

variable {W E : Type} (src dst : Span) (g : Grants) (h : Heap) (m : Model W E)

theorem version_mlir :
    (MLIR.SQLite.Pure.version.run .nil).toOption.bind Except.toOption =
      Examples.sqlite3_libversion_number.body.eval src dst g h m () := rfl

theorem length_mlir (p : Val (.ptr "sqlite3_str")) (k : Nat)
    (safe : p.bits ≠ 0#64 → Ready src .i32 p.bits 24 .eight) :
    (run strLength (k+3) (.cons p.bits .nil)).runMem g h =
      packMem (Examples.sqlite3_str_length.body.eval src dst g h m (p.bits, ())) := by
  erw [MLIR.SQLite.strLength_ssa, SimpleProfiles.length_tree, Examples.length_eval src dst g h m _ safe]
  exact run_pack _ g h

theorem fileSize_mlir (p : Val (.ptr "sqlite3_file")) (q : Val (.ptr "sqlite_int64")) (k : Nat)
    (input : Ready src .i64 p.bits 24 .eight) (output : Ready dst .i64 q.bits 0 .eight) :
    (run fileSize (k+1) (.cons p.bits (.cons q.bits .nil))).runMem g h =
      packMem (Examples.memjrnlFileSize.body.eval src dst g h m (p.bits, q.bits, ())) := by
  erw [MLIR.SQLite.fileSize_ssa, SimpleProfiles.fileSize_tree,
    Examples.fileSize_eval src dst g h m _ _ input output]
  exact run_pack _ g h

theorem enter_mlir (p : Val (.ptr "sqlite3_mutex")) (w w' : W) (tr : List E) :
    (run mutexEnter 1 (.cons p.bits .nil)).runCalls m w tr (some .nil) w' ↔
      Examples.pthreadMutexEnter.body.eval src dst g h m (p.bits, ()) w tr () w' :=
  MLIR.SQLite.mutexEnter_calls m p.bits w w' tr

end Silmaril.SSA.SQLite.LLVMLifting.Tagged
