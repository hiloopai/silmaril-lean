module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests: the lowered `ktreesAst`-profile module

These `#guard`s run in the interpreter. They are executable evidence on samples only, not proofs.
In particular they do not prove `Task.lowerKTrees`.

* **Lowering against the model.** Production `Lower.lowerModule (ktreesAst fs)` and the model
  `ktreesLowered fs` print the same `.plain` WAT text under production `Wat.renderModule`. That
  is the same type fields, function names, type uses, parameters, exports and body
  instructions, including each `call $f_j`.
* **Resolve, then Bridge.** Production `resolveToCore` of the model has the same
  certified-encoder bytes as `ktreesMod fs`, and so does the full production
  `RoundTrip.pipeline (ktreesMod fs)`.
* **The conditions are not vacuous.** A call from an `i32` function to an `i64` function (not
  `callsOk`) is rejected by production lowering. A call to a missing function `$f_5` in a
  two-function model is rejected by production resolution (`unknown function`).

The samples are a self-call, a forward call, and `mixed`: four functions over both widths, with
a nested call under a rotation, a call to a later function, and both signed minima. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolveTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def l32 (v : Int) : KTree .i32 := .lit (BitVec.ofInt 32 v)
def l64 (v : Int) : KTree .i64 := .lit (BitVec.ofInt 64 v)

def selfCall : List (String × KFn) := [("a", ⟨.i32, .call 0 (.param 0) (.param 1)⟩)]

def forward : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (l32 3)⟩), ("b", ⟨.i32, .param 1⟩), ("c", ⟨.i64, .param 0⟩)]

def mixed : List (String × KFn) :=
  [("a", ⟨.i32, .bin .sub (.param 0) (.param 1)⟩),
   ("b", ⟨.i64, .call 3 (l64 (-3)) (.param 1)⟩),
   ("c", ⟨.i32, .call 0 (.bin .rotl (l32 5) (.param 1)) (.call 2 (.param 0) (l32 (-2147483648)))⟩),
   ("d", ⟨.i64, .bin .add (.param 0) (l64 (-9223372036854775808))⟩)]

def mismatched : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.param 1)⟩), ("b", ⟨.i64, .param 0⟩)]

def missing : List (String × KFn) :=
  [("a", ⟨.i32, .call 5 (.param 0) (.param 1)⟩), ("b", ⟨.i32, .param 0⟩)]

def text (m : Target.Text.Module) : Option String :=
  match Wat.renderModule .plain m with
  | .ok s => some s
  | .error _ => none

def lowersOk (fs : List (String × KFn)) : Bool :=
  match Lower.lowerModule (ktreesAst fs) with
  | .ok m => (text m).isSome && text m == text (ktreesLowered fs)
  | .error _ => false

def bytes (m : Silmaril.Wasm.Module) : Option (List UInt8) :=
  match Silmaril.Wasm.Binaryen.Exe.encodeModule? m with
  | .ok bs => some bs
  | .error _ => none

def resolvesOk (fs : List (String × KFn)) : Bool :=
  match resolveToCore (ktreesLowered fs) with
  | .ok w => (bytes w).isSome && bytes w == bytes (ktreesMod fs)
  | .error _ => false

def pipelineOk (fs : List (String × KFn)) : Bool :=
  match RoundTrip.pipeline (ktreesMod fs) with
  | .ok w => (bytes w).isSome && bytes w == bytes (ktreesMod fs)
  | .error _ => false

#guard [selfCall, forward, mixed].all lowersOk
#guard [selfCall, forward, mixed].all resolvesOk
#guard [selfCall, forward, mixed].all pipelineOk

#guard !callsOk mismatched
#guard (Lower.lowerModule (ktreesAst mismatched)).toBool == false
#guard !callsOk missing
#guard (match resolveToCore (ktreesLowered missing) with
  | .error e => e == "unknown function $f_5"
  | .ok _ => false)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolveTests
