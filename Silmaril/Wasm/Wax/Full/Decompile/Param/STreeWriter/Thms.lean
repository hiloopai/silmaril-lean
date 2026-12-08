module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWriter

/-! # The production writer's bytes for nested structured bodies, read back exactly in Core

For every `STree` `e`, with nested value blocks and value `if`s at any depth, these theorems hold:
* **Writer success** (`emits_stBody`): the expression writer emits exactly `stBodyBytes e` from
  any state. The body is hint-free (`hasHints_stBcode`) and fixed by empty hint attachment
  (`attachHints_stBcode`).
* **Body grammar** (`stBody_grammar`): `stBodyBytes e` is in the Core expression grammar at
  `stCode e`. It is derived from the general fragment theorem `CoreGrammar.expr_core`, from
  `frag_stBcode` and resolve's projection `core_st`, and from the determinacy of the writer's
  bytes. There is no `STree`-specific grammar induction.
* **Exact Core read-back** (`stOut_writer`): production `Binary.outputBytes (stOut e)` is
  `frameBytes (stBodyBytes e)`, with the `name` custom section. Those bytes are in `Encodes` at
  `treeMod .i32 (stCode e)`, and `decodeModule` and `decode?` return exactly that module. This is
  read-back at the Core level, not byte identity.

**The only hypothesis** is the size bound `stLen e + 8 < 2 ^ 32`, which is the code section's
`u32` size. `stBytes_length` gives `stLen` in closed form. There is no fuel, no nesting bound and
no rotation restriction.

**With resolve** (`stLowered_writer`). R's `resolve_stLowered` (#9782) gives `stOut e` from the
lowered text `oneFuncLowered .i32 (stTcode e)`, at any resolve options. Composed with the writer,
and with R's Core projection `toCoreModule_stPayload`, `Bridge.encodeChecked (stOut e)` succeeds
on the writer's bytes. This success is derived, not assumed.

**Not claimed here.** This is not a `Pipeline.compile` success theorem. The validator's
acceptance of `(stOut e).payload`, lowering a source to `stTcode e`, and the source parse are
other lanes. None is assumed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem hasHints_stBcode (e : STree) : Binary.hasHints (stBcode e) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.hasHints_stBcode e

theorem attachHints_stBcode (e : STree) : Target.attachHints [] (stBcode e) = .ok (stBcode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.attachHints_stBcode e

/-- **Writer success on the body.** -/
theorem emits_stBody (e : STree) :
    Binary.Decode.Emits (Binary.expr (stBcode e)) (stBodyBytes e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.emits_stBody e

/-- **The body's bytes are in the Core grammar.** -/
theorem stBody_grammar (e : STree) :
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all (stBodyBytes e)
      (stCode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.stBody_grammar e

theorem dataIdxs_stCode (e : STree) :
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs (stCode e) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.dataIdxs_stCode e

theorem stBytes_length (e : STree) : (stBytes e).length = stLen e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.stBytes_length e

/-- **Production writer and exact Core read-back** for any nested structured body, under the
code section's size bound only. -/
theorem stOut_writer {e : STree} (hsz : stLen e + 8 < 2 ^ 32) :
    Binary.outputBytes (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes (stBodyBytes e)) (treeMod .i32 (stCode e)) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        some (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.stOut_writer hsz

/-- **Resolve, then the writer.** Production resolve of the lowered text is `stOut e`. The writer's
bytes for it are `frameBytes (stBodyBytes e)`. The checked encoder accepts them, and they decode to
exactly `treeMod .i32 (stCode e)`. The only hypothesis is the code-section size. -/
theorem stLowered_writer (o : Resolve.Options) {e : STree} (hsz : stLen e + 8 < 2 ^ 32) :
    Resolve.module_ o (oneFuncLowered .i32 (stTcode e)) = .ok (stOut e) ∧
      Binary.outputBytes (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Bridge.encodeChecked (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter.stLowered_writer o hsz

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter
