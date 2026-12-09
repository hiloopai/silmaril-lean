module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineI64.Thms

/-! # Integer constants: Wasm bytes → Wax → WAT → Core, both widths

This index composes existing theorems; it proves nothing new about any stage. Each stage is the
production function:

1. **Bytes → Wax AST.** `Convert.decompileBytes`, as the `wax-decompile` tool runs it, on any
   bytes that the production decoder `Binary.Core.Decode.decodeModule` accepts as the constant
   module (`decompileBytes_constI32_of_decode_valid`, `decompileBytes_constI64_of_decode`).
2. **Wax AST → Wax text.** `Render.render`, to the named texts `constText b` (`render_constAst`)
   and `constModuleText "i64" …` (`render_constI64`).
3. **Wax text → WAT.** `Pipeline.compileWat {} .plain`, to `constWatText t b`
   (`compileWat_constText`, and `compileWat_constI64Text` below from
   `compileWat_render_constI64`).
4. **WAT → Core.** `CoreWat.textCore` reads `constWatText t b` back as the module
   (`textCore_constWatText`).

`bytes_wat_core_constI32` / `bytes_wat_core_constI64` name every stage, from any decoded bytes.
`encoded_wat_core_constI32` / `encoded_wat_core_constI64` start from the production encoder's own
bytes, which exist for every literal (`intConstModule_encodeModule_ok`).
`roundTripBytes_constI32` / `roundTripBytes_constI64` are the whole chain as one `Option`
computation: it returns the decoded module.

**Scope.** Only the fixed zero-parameter, single-function integer-constant template. Wax's WAT is
identifier-form text read by the source elaborator. This is text read-back, not validation, and it
makes no claim about any byte output of `compileWat`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `compileWat` on the named `i64` text, from `compileWat_render_constI64` and
`render_constI64`. -/
theorem compileWat_constI64Text (b : BitVec 64) :
    Pipeline.compileWat {} .plain
        (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")).toUTF8 =
      .ok (constWatText .i64 b) :=
  let ⟨_, hr, hc⟩ := compileWat_render_constI64 b
  Except.ok.inj (hr.symm.trans (render_constI64 b)) ▸ hc

/-- **Bytes → Wax → WAT → Core, `i32`**, from any bytes the production decoder accepts. -/
theorem bytes_wat_core_constI32 {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      Pipeline.compileWat {} .plain (constText b).toUTF8 = .ok (constWatText .i32 b) ∧
      CoreWat.textCore (constWatText .i32 b) = some (constI32 b) :=
  ⟨decompileBytes_constI32_of_decode_valid hd, render_constAst b, compileWat_constText b,
    textCore_constWatText .i32 b⟩

/-- **Bytes → Wax → WAT → Core, `i64`**, from any bytes the production decoder accepts. -/
theorem bytes_wat_core_constI64 {b : BitVec 64} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI64 b)) :
    Convert.decompileBytes bytes = .ok (constModuleAst .i64 (Convert.intLit .i64 b)) ∧
      Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) =
        .ok (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) ∧
      Pipeline.compileWat {} .plain
          (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")).toUTF8 =
        .ok (constWatText .i64 b) ∧
      CoreWat.textCore (constWatText .i64 b) = some (constI64 b) :=
  ⟨decompileBytes_constI64_of_decode hd, render_constI64 b, compileWat_constI64Text b,
    textCore_constWatText .i64 b⟩

/-- **From the encoder's own bytes, `i32`**: they exist for every literal. -/
theorem encoded_wat_core_constI32 (b : BitVec 32) :
    ∃ bs, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      Pipeline.compileWat {} .plain (constText b).toUTF8 = .ok (constWatText .i32 b) ∧
      CoreWat.textCore (constWatText .i32 b) = some (constI32 b) :=
  let ⟨bs, he⟩ := intConstModule_encodeModule_ok .i32 b
  ⟨bs, he, decompileBytes_constI32_of_encoded_valid he, render_constAst b,
    compileWat_constText b, textCore_constWatText .i32 b⟩

/-- **From the encoder's own bytes, `i64`**: they exist for every literal. -/
theorem encoded_wat_core_constI64 (b : BitVec 64) :
    ∃ bs, Binaryen.Exe.encodeModule? (constI64 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ =
        .ok (constModuleAst .i64 (Convert.intLit .i64 b)) ∧
      Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) =
        .ok (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) ∧
      Pipeline.compileWat {} .plain
          (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")).toUTF8 =
        .ok (constWatText .i64 b) ∧
      CoreWat.textCore (constWatText .i64 b) = some (constI64 b) :=
  let ⟨bs, _, _, he, hdb, hr, _⟩ := constI64_bytes_source_compile b
  ⟨bs, he, hdb, hr, compileWat_constI64Text b, textCore_constWatText .i64 b⟩

/-- **The bytes round trip, `i32`**: decompile, render, `compileWat` and `textCore`, as one
`Option` computation, return the module the decoder read. -/
theorem roundTripBytes_constI32 {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    ((Convert.decompileBytes bytes).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI32 b) := by
  obtain ⟨h1, h2, h3, h4⟩ := bytes_wat_core_constI32 hd
  simp only [h1, h2, h3, h4, Except.toOption, Option.bind_some]

/-- **The bytes round trip, `i64`**: decompile, render, `compileWat` and `textCore`, as one
`Option` computation, return the module the decoder read. -/
theorem roundTripBytes_constI64 {b : BitVec 64} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI64 b)) :
    ((Convert.decompileBytes bytes).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI64 b) := by
  obtain ⟨h1, h2, h3, h4⟩ := bytes_wat_core_constI64 hd
  simp only [h1, h2, h3, h4, Except.toOption, Option.bind_some]

end Silmaril.Wasm.Wax.Full.Decompile.Param
