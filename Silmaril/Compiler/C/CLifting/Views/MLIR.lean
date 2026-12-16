module

public import Silmaril.Compiler.C.CLifting.Views.Execution
public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Thms

/-! # Ordered MLIR on checked SQLite C inputs

Pack a defined return into the MLIR result slots. Missing grants still
reject. Call observations retain the whole finite trace and final world.
-/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting.Views

open SSA.SimpleProfiles SSA.SQLite
open CallsABI.Nominal (PtrContext LocalTy Site)
open Silmaril.MLIR.SQLite (run strLength fileSize mutexEnter i64)

def lockSite : Site enter.body := ⟨CallsABI.Nominal.Examples.lock, by decide +kernel⟩

open Silmaril.MLIR.SQLite.Nominal.Locals in
/-- The designator occupies a local slot. Only the embedded object's
pointer is a well-typed argument. Its index survives projection. -/
theorem enter_mlir_sorts :
    let ts := [LocalTy.atom (.fnptr "pthread_mutex_lock"), .atom (.ptr "pthread_mutex_t"),
      .atom (.ptr "sqlite3_mutex")]
    let member : MLIR.Pure.Operands [i64, i64, i64] [i64] := .cons (.there .here) .nil
    let parent : MLIR.Pure.Operands [i64, i64, i64] [i64] := .cons (.there (.there .here)) .nil
    Fits enter .typed ts lockSite member ∧ ¬Fits enter .typed ts lockSite parent ∧
      Fits enter .voidPtr (ts.map LocalTy.voidPtr) lockSite member :=
  by dsimp only; unfold Fits; decide +kernel

variable {ctx : PtrContext Nat}

theorem version_mlir : MLIR.SQLite.Pure.version.run .nil =
    .ok (.ok (Nominal.versionProgram.pureResult ()).bits) := MLIR.SQLite.version_ssa

theorem length_mlir (p : Valid length ctx Nominal.lengthSpec) (g : Grants) (h : Heap) (k : Nat) :
    (run strLength (k+3) (.cons p.val.bits .nil)).runMem g h =
      (Nominal.lengthPacket ctx p.val.voidPtr g h).map (fun (v, h') => (some (.cons v .nil), h')) := by
  erw [MLIR.SQLite.strLength_ssa, runMem_bind, Nominal.lengthPacket_eq ctx p.val p.property, length_tree]
  rw [Option.map_eq_bind]; rfl

theorem size_mlir (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin) (g : Grants) (h : Heap) (k : Nat) :
    (run fileSize (k+1) (.cons f.val.bits (.cons y.val.bits .nil))).runMem g h =
      (sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr g h).map
        (fun (v, h') => (some (.cons v .nil), h')) := by
  erw [MLIR.SQLite.fileSize_ssa, runMem_bind, size_eq f j y bits origin]
  cases (fileSizeBody.tree (f.val.bits, y.val.bits, ())).runMem g h <;> rfl

theorem enter_mlir {W E : Type} (world : W → PtrContext Nat) (m : CallsABI.Model W E)
    (w w' : W) (tr : List E)
    (p : Valid Nominal.enter.locals (world w) mutexSpec) (f : Valid Nominal.enter.locals (world w) lockSpec)
    (bits : f.val.bits = p.val.bits) (origin : f.val.origin = p.val.origin) :
    (run mutexEnter 1 (.cons p.val.bits .nil)).runCalls m w tr (some .nil) w' ↔
      enterPacket world m p.val.voidPtr f.val.metadata w tr () w' := by
  erw [MLIR.SQLite.mutexEnter_calls, enter_eq world m w w' tr p f bits origin, enter_tree, enter_effects]

end Silmaril.Compiler.C.CLifting.Views
