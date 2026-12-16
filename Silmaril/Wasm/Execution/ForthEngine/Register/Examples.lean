module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
public import Silmaril.Wasm.Execution.ForthLinked.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Registration and repeated calls across linked Wasm modules

The fixture exercises the registration instructions without an engine or memory.
Both emitted modules decode to the ASTs used by the checked session.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Examples

open ForthVM (i32)

def statusType : RecType := ⟨[⟨true, [], .func ⟨[], [i32]⟩⟩]⟩

/-- "add" reads the provider's mutable offset. "fail" changes it before trapping. -/
def library : Wasm.Module where
  types := [ForthLinked.wordSignature, statusType]
  globals := [⟨⟨.var, i32⟩, [.intConst .i32 1]⟩]
  tables := [table 1]
  funcs := [
    ⟨⟨1⟩, [], [.intConst .i32 10, .globalSet ⟨0⟩, .unreachable]⟩,
    ⟨⟨0⟩, [], [.localGet ⟨0⟩, .globalGet ⟨0⟩, .intBinOp .i32 .add]⟩]
  exports := [⟨"fail", .func ⟨0⟩⟩, ⟨"add", .func ⟨1⟩⟩]

/-- The slot order differs from the store addresses. Only "apply" guards the call.
The deliberately unchecked exports exercise Core's indirect-call traps. -/
def client : Wasm.Module where
  types := library.types
  imports := [⟨"dict", "add", .func ⟨0⟩⟩, ⟨"dict", "fail", .func ⟨1⟩⟩]
  tables := [table 2]
  elems := [declarations 2]
  funcs := [
    Register.initialize 2 ⟨1⟩,
    ⟨⟨0⟩, [], missing 0 ++ [.if_ (.value i32) [.intConst .i32 (-8)]
      ([.localGet ⟨0⟩] ++ callCode 0 ⟨0⟩)]⟩,
    ⟨⟨1⟩, [], callCode 1 ⟨1⟩⟩,
    ⟨⟨1⟩, [], callCode 0 ⟨1⟩⟩,
    ⟨⟨1⟩, [], callCode 2 ⟨1⟩⟩]
  exports := [⟨"initialize", .func ⟨2⟩⟩, ⟨"apply", .func ⟨3⟩⟩, ⟨"fail", .func ⟨4⟩⟩,
    ⟨"wrongType", .func ⟨5⟩⟩, ⟨"pastEnd", .func ⟨6⟩⟩]

def roundTrip? (m : Wasm.Module) : Option Wasm.Module := do
  let bs ← (Binaryen.Exe.encodeModule? m).toOption
  Binary.Core.decode? ⟨bs.toArray⟩

theorem library_bytes : roundTrip? library = some library := by kernel_rfl

theorem client_bytes : roundTrip? client = some client := by kernel_rfl

open Core SingleThreaded SingleThreaded.Det Session

def libraryInput : Entry.ModuleInput Empty := ⟨{}, library, []⟩

def dict : Entry.Ready Empty := (ForthFunctions.start? neverFail 64 libraryInput).get (by kernel_rfl)

def clientInput : Entry.ModuleInput Empty := ⟨dict.store, client, [.func 1, .func 0]⟩

def ready : Entry.Ready Empty := (ForthFunctions.start? neverFail 64 clientInput).get (by kernel_rfl)

theorem loaded_library : Loaded (profile neverFail) noHost libraryInput dict :=
  Loaded.of_start (n := 64) (by constructor <;> simp [libraryInput]) (by kernel_rfl)

theorem loaded_client : Loaded (profile neverFail) noHost clientInput ready :=
  Loaded.of_start (n := 64) loaded_library.after (by kernel_rfl)

theorem resolved : client.imports.mapM (fun i => if i.moduleName = "dict" then
    (Game.Accept.exportFunc? dict.instance_ i.name).map ExternAddr.func else none) =
    some clientInput.imports := by kernel_rfl

theorem table_addresses : (dict.instance_.tables, ready.instance_.tables) = ([0], [1]) := by kernel_rfl

theorem missing_import (fuel : Nat) :
    ForthFunctions.start? neverFail fuel { clientInput with imports := [.func 1] } = none := by kernel_rfl

theorem swapped_signatures (fuel : Nat) :
    ForthFunctions.start? neverFail fuel { clientInput with imports := [.func 0, .func 1] } = none :=
  by kernel_rfl

/-- The first "fail" traps on a null slot and leaves the offset at one. The
second runs the provider. Its write survives both the trap and reinitialization. -/
def queries : List Request :=
  [⟨"apply", [.i32 41]⟩, ⟨"fail", []⟩, ⟨"initialize", []⟩, ⟨"apply", [.i32 41]⟩,
    ⟨"wrongType", []⟩, ⟨"pastEnd", []⟩, ⟨"fail", []⟩, ⟨"initialize", []⟩, ⟨"apply", [.i32 41]⟩]

def replies : List Reply :=
  [.done (.values [.i32 (-8)]), .done .trap, .done (.values [.i32 0]), .done (.values [.i32 42]),
    .done .trap, .done .trap, .done .trap, .done (.values [.i32 0]), .done (.values [.i32 51])]

/-- All state changes are accounted for by registration and the provider's write. -/
def finalStore : Store Empty :=
  (installed ready.store ready.instance_ 2).setGlobal (dict.instance_.globals.headD 0) (.i32 10)

theorem tracked : run? neverFail 64 ready.instance_ ready.store queries = some (finalStore, replies) :=
  by kernel_rfl

theorem run_core : Run (Call (profile neverFail) noHost ready.instance_) ready.store queries finalStore replies :=
  (run_iff loaded_client.after).mpr ⟨64, tracked⟩

/-- Exact finite outcomes in the deterministic host-free profile. -/
theorem run_core_iff (t : Store Empty) (rs : List Reply) :
    Run (Call (profile neverFail) noHost ready.instance_) ready.store queries t rs ↔
      t = finalStore ∧ rs = replies := by
  refine ⟨fun h => Run.unique (f := Call (profile neverFail) noHost ready.instance_) Call.unique h run_core, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact run_core

/-- No imported words. The declarative segment and table are both empty. -/
def emptyClient : Wasm.Module where
  types := [statusType]
  tables := [table 0]
  elems := [declarations 0]
  funcs := [Register.initialize 0 ⟨0⟩]
  exports := [⟨"initialize", .func ⟨0⟩⟩]

theorem empty_bytes : roundTrip? emptyClient = some emptyClient := by kernel_rfl

theorem empty_init :
    trace? neverFail 64 64 (⟨{}, emptyClient, []⟩ : Entry.ModuleInput Empty)
      [⟨"initialize", []⟩, ⟨"initialize", []⟩] = some [.done (.values [.i32 0]), .done (.values [.i32 0])] :=
  by kernel_rfl

end Silmaril.Wasm.Execution.ForthEngine.Register.Examples
