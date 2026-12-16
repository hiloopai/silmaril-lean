module

public import Silmaril.SSA.MLIR.SQLite.ImportLLVM.Thms
public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Execution
public import Silmaril.SSA.SQLite.LLVMLifting.Views.Profiles
public import Silmaril.SSA.SQLite.LLVMLifting.Views.Translation

/-! Ordered MLIR for checked Clang invocations in either pointer view.
Four functions also have nominal MLIR bodies with object checks. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions.LLVM

open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.LLVMLifting (Fixture)
open Silmaril.SSA.SQLite.CallsABI.Nominal (Dialect View PtrContext)
open Silmaril.SSA.SQLite.LLVMLifting.Examples (sqlite3_libversion_number sqlite3_str_length
  memjrnlFileSize pthreadMutexEnter)
open Silmaril.SSA.SQLite.LLVMLifting.Views (Binding Invocation Translation Pointers projectArgs
  SharedObjects required span length_profile file_profile enter_profile)
open Silmaril.SSA.SimpleProfiles (Grants Heap)
open Silmaril.SSA.SimpleProfiles.Nominal (Objects runMemory runHelpers)
open ImportLLVM (translate input checked translate_tree)

variable {f : Fixture} {text : String} {d : Dialect} {r : Binding f text d}
variable {Id W E : Type} {ctx : PtrContext Id} {ps : Pointers Id}

/-- Includes the fixed AND expansion for the guarded roundup. The complete
ordered request trees agree before choosing a heap or an external handler. -/
theorem translated_tree {v : View} {a : (v.body d.body).self.sig.Args}
    (i : Invocation r v a ctx ps) (t : Translation (v.body d.body).eraseEnv f.body) (k : Nat) :
    run (translate _ f.body i.rewrite.permitted).cfg (k+3) (input _ (r.args v a)) =
      (t.tree (r.args v a)).bind (fun x => .done (some (pack f.body.sig.result x))) := by
  rw [t.agrees i.rewrite.permitted]
  exact translate_tree _ _ _ _ k

/-- Each certificate carries the original type and layout checks, the
object evidence and LLVM definedness. Compare even denied accesses. -/
theorem invocation_project {a : d.body.self.sig.Args}
    (orig : Invocation r .typed a ctx ps) (proj : Invocation r .voidPtr (projectArgs _ a) ctx ps)
    (g : Grants) (h : Heap) (m : Model W E) (k : Nat) :
    f.body.kind.observe g h m (run (translate _ f.body orig.rewrite.permitted).cfg
      (k+3) (input _ (r.args .typed a))) =
    f.body.kind.observe g h m (run (translate _ f.body proj.rewrite.permitted).cfg
      (k+3) (input _ (r.args .voidPtr (projectArgs _ a)))) := by
  rw [checked orig.rewrite, checked proj.rewrite, Binding.args_project]

/-- LLVM retains additional GEP, index and address sorts even when MLIR
uses a single field operation. The selected layouts agree exactly. -/
theorem sources_fit (v : View) :
    SourceFits SSA.SimpleProfiles.Nominal.version false (required sqlite3_libversion_number) v ∧
    SourceFits SSA.SimpleProfiles.Nominal.length true (required sqlite3_str_length) v ∧
    SourceFits SSA.SimpleProfiles.Nominal.fileSize false (required memjrnlFileSize) v ∧
    SourceFits SSA.SimpleProfiles.Nominal.enter false (required pthreadMutexEnter) v :=
  by cases v <;> decide +kernel

variable {snap : PtrContext Nat} {ptrs : Pointers Nat} {os : Objects} {p out : BitVec 64}
variable (g : Grants) (h : Heap) (m : Model W E) (n : Nat)

theorem version_eval (src dst : SSA.SimpleProfiles.Span) :
    run version.voidPtr.code (n+1) .nil =
      .done ((sqlite3_libversion_number.body.eval src dst g h m ()).map (fun x => .cons x .nil)) :=
  rfl

theorem length_eval (shared : SharedObjects snap os [("sqlite3_str", p)])
    (ok : ptrs.Valid d snap sqlite3_str_length (p, ())) :
    runMemory os g (run length.voidPtr.code (n+3) (.cons p .nil)) h =
      (sqlite3_str_length.body.eval (span snap ptrs.src) (span snap ptrs.dst) g h m (p, ())).map
        (fun (v, after) => (some (.cons v .nil), after)) := by
  erw [Function.run_project, length_tree, map_memory, length_profile g h m shared ok]
  rfl

theorem size_eval (shared : SharedObjects snap os [("MemJournal", p), ("sqlite_int64", out)])
    (ok : ptrs.Valid d snap memjrnlFileSize (p, out, ())) :
    runMemory os g (run size.voidPtr.code (n+1) (.cons p (.cons out .nil))) h =
      (memjrnlFileSize.body.eval (span snap ptrs.src) (span snap ptrs.dst) g h m (p, out, ())).map
        (fun (v, after) => (some (.cons v .nil), after)) := by
  erw [Function.run_project, size_tree, map_memory, file_profile g h m shared ok]
  rfl

theorem enter_eval (objects : W → Objects) (w : W) (tr : List E) (w' : W)
    (shared : SharedObjects snap (objects w) [("sqlite3_mutex", p), ("pthread_mutex_t", p)])
    (ok : ptrs.Valid d snap pthreadMutexEnter (p, ())) :
    runHelpers objects m (run enter.voidPtr.code (n+1) (.cons p .nil)) w tr (some .nil) w' ↔
      pthreadMutexEnter.body.eval (span snap ptrs.src) (span snap ptrs.dst) g h m (p, ()) w tr () w' := by
  change runHelpers objects m (run enter.voidPtr.code 1 _) w tr (some .nil) w' ↔ _
  erw [enter_profile g h m objects w tr w' shared ok, enter_compatible, mutexEnter_calls,
    SSA.SimpleProfiles.Nominal.enter_checked]

end Silmaril.MLIR.SQLite.Nominal.Functions.LLVM
