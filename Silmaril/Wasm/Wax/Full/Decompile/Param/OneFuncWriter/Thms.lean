module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms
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

**The all-`i32` single-`if` model** (`iMod_writer_of`). Under the stated body obligation
`Task.iteBody c a b body`, the writer's bytes decode to exactly `iMod c a b`, and
`Convert.decompileBytes` gives `iAst c a b`. The data-index side condition is proved for every
tree triple (`dataIdxs_ite`).

**What remains for `iMod`, and who owns it.**
* `Task.iteBody`: the expression bytes of the resolved `if` body are in `Core.Expr` at
  `iteTopCode .i32 c a b`. That needs `local.get`, the `i32` binary operators, `block (result
  i32)` and `if (result i32) … else … end`. This is stages 2–3 of the bridge's unconditional
  writer theorem (`docs/projects/wasm-wax-full-bridge.md`), and is not duplicated here. The writer
  side of it (`Emits`) is the merged `rb_expr` (`Fits.instrs`). Empty hint attachment holds for
  every body, but that lemma is not public yet.

**On the production resolved output.** R (#9558) proves `Resolve.module_ … (itLowered c a b) =
.ok (itOutput c a b)` and `toCoreModule (itPayload c a b) = .ok (iMod c a b, {})`. V (#9560) proves
`Pipeline.toOutput po m = .ok (itOutput c a b)` from lowering. `itOutput c a b` is
`oneFuncOut (itBcode c a b)` by `rfl` (`itOutput_eq`). So the writer theorems apply to it directly:
* `itOutput_writer_of`: writer bytes, derived `encodeChecked` success, exact Core read-back, and
  decompilation;
* `toOutput_writer_of`: the same after production `toOutput`, still under the lowering premise.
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

/-- **The `if` model, under the body obligation.** The production writer's bytes for the resolved
output decode, exactly at the Core level, to `iMod c a b`, and decompile to `iAst c a b`. -/
theorem iMod_writer_of {c a b : BTree} {body : List Target.BInstr} (h : Task.iteBody c a b body) :
    ∃ bb, Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes bb) (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ = .ok (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes bb).toArray⟩ = some (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes bb).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.iMod_writer_of h

/-- R's resolved output (#9558) is the one-function output around `itBcode c a b`. -/
theorem itOutput_eq (c a b : BTree) : itOutput c a b = oneFuncOut (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_eq c a b

/-- **W on the production resolved output**, under the body obligation. The writer's bytes for
`itOutput c a b` are `frameBytes bb`. `encodeChecked` succeeds on them; this is derived, not
assumed. They decode to exactly `iMod c a b` and decompile to `iAst c a b`. -/
theorem itOutput_writer_of {c a b : BTree} (h : Task.iteBody c a b (itBcode c a b)) :
    ∃ bb, Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Bridge.encodeChecked (itOutput c a b) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ = .ok (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes bb).toArray⟩ = some (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes bb).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_writer_of h

/-- **Production `toOutput`, then the writer**, under the lowering premise and the body
obligation. -/
theorem toOutput_writer_of (po : Options) {m : Module Loc} {c a b : BTree}
    (hL : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (itLowered c a b))
    (h : Task.iteBody c a b (itBcode c a b)) :
    ∃ bb, Pipeline.toOutput po m = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ = .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes bb).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.toOutput_writer_of po hL h

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
