module

import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

/-! # Executable regression tests: production lowering of the constant-global module

These `#guard`s run in the interpreter. They are **executable evidence on samples only, not
proofs**, and they prove no lowering theorem. They check:

* **Lowering against the model.** Production `Lower.lowerModule (gConstAst b)` agrees with
  `gConstLowered (Literal.intSpelling b)` field by field:
  - the type group;
  - the global's name, global type, initializer (an `i32.const` with exactly the model's
    spelling) and exports;
  - the function's name, type use, locals, body (`global.get $g_0`), exports and priority.
* **Lower, then resolve.** Production `resolveToCore` of the production-lowered module has the
  same certified-encoder bytes as `gConstI32 b`.

The samples are `0`, `1`, `-1`, `42`, `-7`, `123456`, the signed maximum and the signed minimum.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolveTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- An instruction's shape: an `i32` constant with its exact spelling, or a `global.get`. -/
def shape : Target.TInstr → Option (Option String × Option Target.TIdx)
  | .const (.i32 s) => some (some s, none)
  | .globalGet x => some (none, some x)
  | _ => none

/-- Two instruction lists agree position by position, both made only of these shapes. -/
def sameInstrs (b b' : List Target.TInstr) : Bool :=
  b.all (fun i => (shape i).isSome) && b'.all (fun i => (shape i).isSome) &&
    decide (b.map shape = b'.map shape)

/-- The two lowered modules agree field by field. -/
def sameFields : List Target.Text.ModuleField → List Target.Text.ModuleField → Bool
  | [.types g, .global gi gt init gex, .func i tu ls b ex pr],
    [.types g', .global gi' gt' init' gex', .func i' tu' ls' b' ex' pr'] =>
    decide (g.toList.map (·.1) = g'.toList.map (·.1)) &&
      (g.toList.map fun (_, s) => (match s.typ with | .func f => some f | _ => none,
        s.supertype.isNone, s.final, s.descriptor.isNone, s.describes.isNone)) ==
      (g'.toList.map fun (_, s) => (match s.typ with | .func f => some f | _ => none,
        s.supertype.isNone, s.final, s.descriptor.isNone, s.describes.isNone)) &&
      decide (gi = gi') && decide (gt = gt') && sameInstrs init init' && decide (gex = gex') &&
      decide (i = i') && decide (tu = tu') && decide (ls = ls') && sameInstrs b b' &&
      decide (ex = ex') && pr.isNone && pr'.isNone
  | _, _ => false

def lowersOk (b : BitVec 32) : Bool :=
  match Lower.lowerModule (gConstAst b) with
  | .ok m => m.name.isNone && sameFields m.fields (gConstLowered (Literal.intSpelling b)).fields
  | .error _ => false

/-- Production lowering, then production `resolveToCore`, has the bytes of `gConstI32 b`. -/
def resolvesOk (b : BitVec 32) : Bool :=
  match Lower.lowerModule (gConstAst b) with
  | .ok m => match resolveToCore m, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) with
    | .ok w, .ok bs => match Silmaril.Wasm.Binaryen.Exe.encodeModule? w with
      | .ok bs' => bs == bs'
      | .error _ => false
    | _, _ => false
  | .error _ => false

def samples : List (BitVec 32) :=
  [0, 1, -1, 42, -7, 123456, 2147483647, -2147483648].map (BitVec.ofInt 32)

#guard samples.all lowersOk
#guard samples.all resolvesOk
-- The comparison distinguishes spellings, and constants from global reads.
#guard !sameInstrs [.const (.i32 "-7")] [.const (.i32 "7")]
#guard !sameInstrs [.globalGet (.id "g_0")] [.globalGet (.id "g_1")]
#guard !sameInstrs [.globalGet (.id "g_0")] [.const (.i32 "0")]
-- A model with the wrong spelling is rejected.
#guard match Lower.lowerModule (gConstAst (BitVec.ofInt 32 (-7))) with
  | .ok m => !sameFields m.fields (gConstLowered "7").fields
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolveTests
