module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncWriter

/-! # The production writer's bytes are in the Core grammar, custom `name` section included

These are statements about **`Binary.outputBytes`**, the Wasm writer that `Pipeline.compile` runs.
They are not about the certified encoder `Binaryen.Exe.encodeModule?`. The read-back is **exact at
the Core level**: the certified decoder returns exactly the Core module. No byte equality with
any other encoder is claimed. The writer's bytes contain a `name` custom section that
`encodeModule?` does not write.

**Writer success is proved, not assumed.** Nothing here takes `Bridge.encodeChecked … = .ok`
as a premise. `encodeChecked_oneFuncOut` *derives* that success from the two halves below, so
`Decode.decodeModule_encodeChecked` (#8049) becomes usable without assuming it.

For the one-function output `oneFuncOut body`, and expression bytes `bb` that the writer emits for
`body` (`Emits (expr body) bb`):

1. **Writer equation** (`outputBytes_oneFuncOut`): `Binary.outputBytes (oneFuncOut body)` is
   exactly `frameBytes bb`. It needs `body` to be hint-free and fixed by empty hint attachment,
   and the code section's size to fit a `u32`. The custom `name` section is computed from the
   metadata. No code-metadata or `target_features` section is written.
2. **Core grammar** (`frameBytes_encodes`): if `bb` is in the Core expression grammar at `code`,
   and `code` mentions no data index, then `frameBytes bb` is in `Binary.Core.Encodes` at
   `treeMod .i32 code`. The `name` section is accepted by the grammar's `Customs` slot after the
   code section. The other sections are proved through the certified encoder's soundness lemmas
   on the same bytes.
3. **Composition** (`writer_core`): writer success, the grammar, and exact Core read-back by
   `Decode.decodeModule` and `decode?`.

**The all-`i32` single-`if` model, on R's resolved output.** R (#9558) proves
`Resolve.module_ … (itLowered c a b) = .ok (itOutput c a b)` and
`toCoreModule (itPayload c a b) = .ok (iMod c a b, {})`. V (#9560) proves
`Pipeline.toOutput po m = .ok (itOutput c a b)` from lowering. Here:
* `itOutput_eq`: `itOutput c a b = oneFuncOut (itBcode c a b)`, by `rfl`;
* on the actual body, proved by induction on the trees:
  * `hasHints_itBcode`: the body is hint-free;
  * `attachHints_itBcode`: empty hint attachment leaves it unchanged;
  * `fits_itBcode`: it is within the writer's bounds;
* `emits_itBcode`: the writer emits exactly `itBodyBytes c a b` from any state. This is the
  merged `rb_expr`, so **writer success is proved**;
* `itOutput_writer_of`: the writer's bytes for `itOutput c a b` are
  `frameBytes (itBodyBytes c a b)`. `encodeChecked` succeeds on them; this is derived. They
  `Encodes` and decode to exactly `iMod c a b`, and `decompileBytes` gives `iAst c a b`;
* `toOutput_writer_of`: the same after production `Pipeline.toOutput`, under the lowering premise;
* `toOutput_writer_ite`: the lowering premise discharged by I4's `lowerIT_of` (#9536) for any
  module equal to `iAst c a b` up to locations, under `iNoRot` and the fuel bound.

**What remains.** There are two explicit hypotheses, neither of which assumes writer success:
* `Task.iteGrammar c a b`: the body's expression bytes are in `Core.Expr` at `iteTopCode .i32 c a
  b`. This is stages 2–3 of the bridge's unconditional writer theorem
  (`docs/projects/wasm-wax-full-bridge.md`), restricted to `local.get`, the `i32` binary
  operators, `block` and `if`. It is not duplicated here;
* the byte-size bound `(codeContent (itBodyBytes c a b)).length < 2 ^ 32`: the code section's
  size must fit the `u32` that the writer writes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Writer equation.** The production writer's bytes for `oneFuncOut body` are
`frameBytes bb`, where `bb` is what the expression writer emits for `body`. -/
theorem outputBytes_oneFuncOut {body : List Target.BInstr} {bb : List UInt8}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32) :
    Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.outputBytes_oneFuncOut he hh ha hlen

/-- **Core grammar, `name` section included.** The writer's frame around Core expression bytes
`bb` of `code` encodes `treeMod .i32 code`. -/
theorem frameBytes_encodes {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hlen : (codeContent bb).length < 2 ^ 32) :
    Silmaril.Wasm.Binary.Core.Encodes (frameBytes bb) (treeMod .i32 code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.frame_encodes hg hd hlen

/-- **Writer success, grammar and exact Core read-back**, composed. -/
theorem writer_core {body : List Target.BInstr} {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = []) :
    Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes bb) (treeMod .i32 code) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ =
        .ok (treeMod .i32 code) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes bb).toArray⟩ = some (treeMod .i32 code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.writer_core he hh ha hlen hg hd

/-- **The checked encoder succeeds, derived rather than assumed.** Given the bridge projection of
the payload, `Bridge.encodeChecked` returns exactly the writer's bytes. -/
theorem encodeChecked_oneFuncOut {body : List Target.BInstr} {bb : List UInt8}
    {code : Silmaril.Wasm.Expr} {l : Bridge.Layout}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hp : Bridge.toCoreModule (oneFuncPayload body) = .ok (treeMod .i32 code, l)) :
    Bridge.encodeChecked (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.encodeChecked_oneFuncOut he hh ha hlen hg hd hp

/-- The `if` model's Core code mentions no data index, for every tree triple. -/
theorem dataIdxs_ite (c a b : BTree) :
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs (iteTopCode .i32 c a b) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.dataIdxs_ite c a b

/-- R's resolved output (#9558) is the one-function output around `itBcode c a b`. -/
theorem itOutput_eq (c a b : BTree) : itOutput c a b = oneFuncOut (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_eq c a b

/-- R's resolved body is hint-free. -/
theorem hasHints_itBcode (c a b : BTree) : Binary.hasHints (itBcode c a b) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.hasHints_itBcode c a b

/-- Empty hint attachment leaves R's resolved body unchanged. -/
theorem attachHints_itBcode (c a b : BTree) :
    Target.attachHints [] (itBcode c a b) = .ok (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.attachHints_itBcode c a b

/-- R's resolved body is within the writer's bounds. -/
theorem fits_itBcode (c a b : BTree) : Binary.Decode.Fits.instrs (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.fits_itBcode c a b

/-- **Writer success on the body.** The expression writer emits exactly `itBodyBytes c a b`, from
any state. -/
theorem emits_itBcode (c a b : BTree) :
    Binary.Decode.Emits (Binary.expr (itBcode c a b)) (itBodyBytes c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_itBcode c a b

/-- **W on the production resolved output.** Only the body grammar `Task.iteGrammar` and the
code section's byte-size bound are hypotheses; writer success is proved. The writer's bytes for
`itOutput c a b` are `frameBytes (itBodyBytes c a b)`, including the `name` custom section.
`encodeChecked` succeeds on them (derived). They encode and decode to exactly `iMod c a b`, and
decompile to `iAst c a b`. -/
theorem itOutput_writer_of {c a b : BTree} (hg : Task.iteGrammar c a b)
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Bridge.encodeChecked (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes (itBodyBytes c a b)) (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        some (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_writer_of hg hsz

/-- **Production `toOutput`, then the writer**, under the lowering premise, the body grammar and
the byte-size bound. -/
theorem toOutput_writer_of (po : Options) {m : Module Loc} {c a b : BTree}
    (hL : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (itLowered c a b))
    (hg : Task.iteGrammar c a b) (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput po m = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.toOutput_writer_of po hL hg hsz

/-- **I4, `toOutput`, then the writer.** Any module equal to `iAst c a b` up to locations goes
through production `Pipeline.toOutput {}` to `itOutput c a b`, under `iNoRot` and the fuel bound
of I4 (#9536, `lowerIT_of`). The writer then gives `frameBytes (itBodyBytes c a b)`, which
decodes to exactly `iMod c a b` and decompiles to `iAst c a b`. Only the body grammar and the
byte-size bound remain as hypotheses. -/
theorem toOutput_writer_ite {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) {p : Module Loc} (hp : SameUpToLoc p (iAst c a b))
    (hg : Task.iteGrammar c a b) (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput {} p = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.toOutput_writer_ite hr hd hp hg hsz

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
