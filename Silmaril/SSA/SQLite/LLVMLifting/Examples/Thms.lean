module

public import Silmaril.SSA.SQLite.LLVMLifting.Iter.Thms
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Defs

/-! # Clang forms and Neel Krishnaswami's typed λ_iter

These equalities compare trees before choosing any grant or call handler.
Together with `Body.lower_correct` they lift the LLVM observations.
-/

public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Examples

open SQLite.CallsABI
open SimpleProfiles (Span Heap Grants)

/-- An independent allowlist, keyed by the caller. The other functions
have no allowed calls. -/
@[expose] def permittedCalls (caller : String) : Env :=
  if caller = "pthreadMutexEnter" then [pthreadMutexLock]
  else if caller = "pthreadMutexLeave" then [Mutex.unlock.decl]
  else []

/-- Measured coverage on the pinned catalog, including the one unsupported
scalar opcode in the shared λ_iter dialect. -/
theorem catalog_coverage :
    catalog.length = 19 ∧
      (catalog.filter (fun f => (f.body.compile? (permittedCalls f.name)).isNone)).map Fixture.name =
        ["sqlite3MemRoundup"] := by decide +kernel

theorem version_tree :
    sqlite3_libversion_number.body.lower [] trivial () = SimpleProfiles.versionBody.tree () :=
  SimpleProfiles.version_tree.symm

theorem length_tree (p : BitVec 64) :
    sqlite3_str_length.body.lower [] trivial (p, ()) = SimpleProfiles.lengthBody.tree (p, ()) :=
  (SimpleProfiles.length_tree p).symm

theorem fileSize_tree (p out : BitVec 64) :
    memjrnlFileSize.body.lower [] trivial (p, out, ()) = SimpleProfiles.fileSizeBody.tree (p, out, ()) :=
  (SimpleProfiles.fileSize_tree p out).symm

theorem enter_tree (p : BitVec 64) :
    pthreadMutexEnter.body.lower [pthreadMutexLock] lockSite.allowed (p, ()) =
      SimpleProfiles.enterBody.tree (p, ()) :=
  (SimpleProfiles.enter_tree p).symm

variable {W E : Type} (src dst : Span) (g : Grants) (h : Heap) (m : Model W E)

theorem version_eval :
    sqlite3_libversion_number.body.eval src dst g h m () = some 3054001#32 := rfl

theorem length_eval (p : BitVec 64) (safe : p ≠ 0#64 → Ready src .i32 p 24 .eight) :
    sqlite3_str_length.body.eval src dst g h m (p, ()) =
      (SimpleProfiles.sqlite3_str_length p).runMem g h :=
  sqlite3_str_length.body.lower_correct [] trivial (p, ()) src dst safe g h m

theorem fileSize_eval (p out : BitVec 64)
    (read : Ready src .i64 p 24 .eight) (write : Ready dst .i64 out 0 .eight) :
    memjrnlFileSize.body.eval src dst g h m (p, out, ()) =
      (SimpleProfiles.memjrnlFileSize p out).runMem g h :=
  memjrnlFileSize.body.lower_correct [] trivial (p, out, ()) src dst ⟨read, write⟩ g h m

theorem enter_eval (p : BitVec 64) :
    pthreadMutexEnter.body.eval src dst g h m (p, ()) =
      (SimpleProfiles.pthreadMutexEnter p).runCalls m :=
  pthreadMutexEnter.body.lower_correct [pthreadMutexLock] lockSite.allowed (p, ()) src dst trivial g h m

theorem roundup_eval (x : BitVec 32) (fits : x.saddOverflow 7 = false) :
    sqlite3MemRoundup.body.eval src dst g h m (x, ()) = some ((x + 7#32) &&& 0xfffffff8#32) :=
  roundup_eq x fits

end Silmaril.SSA.SQLite.LLVMLifting.Examples
