module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms
import Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views.Profiles

/-! # LLVM to the four nominal SQLite λ_iter programs

These comparisons derive the profile interpreter's object checks from
the LLVM pointer checks. `SimpleProfiles.Nominal.viaVoid_eq` identifies
the two lowerings of each nominal term.
-/

public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SimpleProfiles.Nominal (Objects versionProgram lengthProgram fileProgram enterProgram
  nChar endpoint sizeOut mutex runMemory runHelpers)
open SQLite.CallsABI.Nominal (Dialect PtrContext)

variable {d : Dialect} {ctx : PtrContext Nat} {os : Objects} {ps : Pointers Nat}
variable {p out : BitVec 64}

/-- Non-null inputs give both the LLVM alignment and a live SSA member. -/
theorem length_guards (shared : SharedObjects ctx os [("sqlite3_str", p)])
    (ok : ps.Valid d ctx Examples.sqlite3_str_length (p, ())) (nz : p ≠ 0#64) :
    Ready (span ctx ps.src) .i32 p 24 .eight ∧ nChar.live os p :=
  Proofs.SSA.SQLite.LLVMLifting.Views.length_guards shared ok nz

/-- The file handle and journal share a location. No separation is
required between the source and out-parameter. -/
theorem file_guards (shared : SharedObjects ctx os [("MemJournal", p), ("sqlite_int64", out)])
    (ok : ps.Valid d ctx Examples.memjrnlFileSize (p, out, ())) :
    (Ready (span ctx ps.src) .i64 p 24 .eight ∧ endpoint.live os p) ∧
    (Ready (span ctx ps.dst) .i64 out 0 .eight ∧ sizeOut.live os out) :=
  Proofs.SSA.SQLite.LLVMLifting.Views.file_guards shared ok

theorem mutex_live (shared : SharedObjects ctx os [("sqlite3_mutex", p), ("pthread_mutex_t", p)])
    (ok : ps.Valid d ctx Examples.pthreadMutexEnter (p, ())) : mutex.live os p :=
  Proofs.SSA.SQLite.LLVMLifting.Views.mutex_live shared ok

variable {W E : Type} (g : SimpleProfiles.Grants) (h : SimpleProfiles.Heap) (m : CallsABI.Model W E)

theorem version_profile (src dst : SimpleProfiles.Span) :
    Examples.sqlite3_libversion_number.body.eval src dst g h m () =
      some (versionProgram.pureResult ()).bits := rfl

theorem length_profile (shared : SharedObjects ctx os [("sqlite3_str", p)])
    (ok : ps.Valid d ctx Examples.sqlite3_str_length (p, ())) :
    Examples.sqlite3_str_length.body.eval (span ctx ps.src) (span ctx ps.dst) g h m (p, ()) =
      runMemory os g (lengthProgram.tree (p, ())) h :=
  (Examples.length_eval _ _ g h m p (fun nz => (length_guards shared ok nz).1)).trans
    (SimpleProfiles.Nominal.length_checked os g h p (fun nz => (length_guards shared ok nz).2)).symm

theorem file_profile (shared : SharedObjects ctx os [("MemJournal", p), ("sqlite_int64", out)])
    (ok : ps.Valid d ctx Examples.memjrnlFileSize (p, out, ())) :
    Examples.memjrnlFileSize.body.eval (span ctx ps.src) (span ctx ps.dst) g h m (p, out, ()) =
      runMemory os g (fileProgram.tree (p, out, ())) h := by
  obtain ⟨⟨rd, src⟩, ⟨wr, dst⟩⟩ := file_guards shared ok
  exact (Examples.fileSize_eval _ _ g h m p out rd wr).trans
    (SimpleProfiles.Nominal.file_checked os g h p out src dst).symm

/-- The snapshot agreement is needed only at call entry. The handler
may reject, return a nonzero status or change the world. -/
theorem enter_profile (objects : W → Objects) (w : W) (tr : List E) (w' : W)
    (shared : SharedObjects ctx (objects w) [("sqlite3_mutex", p), ("pthread_mutex_t", p)])
    (ok : ps.Valid d ctx Examples.pthreadMutexEnter (p, ())) :
    Examples.pthreadMutexEnter.body.eval (span ctx ps.src) (span ctx ps.dst) g h m (p, ()) w tr () w' ↔
      runHelpers objects m (enterProgram.tree (p, ())) w tr () w' := by
  erw [SimpleProfiles.Nominal.enter_checked]
  exact ⟨fun ret => ⟨mutex_live shared ok, ret⟩, And.right⟩

end Silmaril.SSA.SQLite.LLVMLifting.Views
