module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytes.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytes.Thms

/-! # `BTree` bytes: executable samples and checked instances

* **Executable samples** (`#guard`, run in the interpreter; evidence on samples, not proofs). On
  `bRight`, `bBody` and `bRep`:
  * the production encoder `encodeModule?` succeeds on `bMod t e`;
  * production `decompileBytes` of its bytes is `bAst t e` (compared by `repr`);
  * production render, `parseString` and `compileCore` return `bMod t e`;
  * re-encoding gives the same bytes.

  Encoder success, and so the exact-bytes fixpoint, is **not proved** for all trees; these are
  samples.
* **Checked instance** (`example`): `bytes_compileCore_bt_of_encoded` on `bRight`, conditional on
  the encoder's success, with `NoRot` and the shared bound discharged. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

meta section

/-- Encode, decompile, render, parse, `compileCore`, re-encode, all on production. -/
def bytesRoundTrips (t : Silmaril.Wasm.IntType) (e : BTree) : Bool :=
  match Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) with
  | .error _ => false
  | .ok bs =>
    match Convert.decompileBytes ⟨bs.toArray⟩ with
    | .error _ => false
    | .ok a =>
      reprStr a == reprStr (bAst t e) &&
      match Render.render a with
      | .error _ => false
      | .ok s =>
        match parseString s with
        | .error _ => false
        | .ok p =>
          match RoundTrip.compileCore p with
          | .error _ => false
          | .ok m =>
            reprStr m == reprStr (bMod t e) &&
            match Silmaril.Wasm.Binaryen.Exe.encodeModule? m with
            | .ok bs' => bs' == bs
            | .error _ => false

#guard bytesRoundTrips .i64 bRight
#guard bytesRoundTrips .i32 bBody
#guard bytesRoundTrips .i32 bRep

end

/-- `bytes_compileCore_bt_of_encoded` on `bRight`, given the encoder's success. -/
example (bs : List UInt8)
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i64 bRight) = .ok bs) :
    ∃ str p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst .i64 bRight) ∧
      Render.render (bAst .i64 bRight) = .ok str ∧ parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (bMod .i64 bRight) :=
  bytes_compileCore_bt_of_encoded henc (by decide) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesTests
