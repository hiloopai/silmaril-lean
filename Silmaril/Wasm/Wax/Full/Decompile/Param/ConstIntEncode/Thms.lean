module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntEncode

/-! # Encoder success on integer-constant modules, and bytes → source → compile for `i64`

**Encoder success, both widths** (`intConstModule_encodeModule_ok`). For every `t` and every
`b : BitVec t.width`, production `Binaryen.Exe.encodeModule?` succeeds on the exported
integer-constant module `constModule (.num (.int t)) (.intConst t b)`. That module is `constI64 b`
for `t = .i64` (an `abbrev`) and `constI32 b` for `t = .i32` (`constI32_eq`). There is no size
premise: the module has fixed size. The proof reuses the XTree encoder's literal bound and #9241's
section helpers. No encoder lemma is restated, and there is no production change.

**Read-back** (`intConstModule_withinLocalsLimit`, `decode_constI64_of_encoded`). The encoder's own
bytes decode back as the module, by the generic `decode?_encodeModule?`. This is about those bytes
only, not about arbitrary decoder-accepted encodings.

**`i64`: every stage named, no premise** (`constI64_bytes_source_compile`). For every
`b : BitVec 64`:
* the encoder returns some bytes `bs`;
* those bytes decompile to the template's AST `constModuleAst .i64 (intLit .i64 b)`;
* the AST renders to the exact text `constModuleText "i64" ("(" ++ intSpelling b ++ " : i64)")`;
* the production parser reads that text back as the located AST `constI64AstAt b ls lc`;
* `compileCore` of the located AST is `constI64 b` (#9248);
* **re-encode equality:** `compileCore` followed by `encodeModule?` returns the same `bs`.

**Not claimed here:** `Pipeline.compile`, `Pipeline.compileWat` and WAT text. Those are separate.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Exe

/-- **Production encoder success** on the exported integer-constant module, both widths. -/
theorem intConstModule_encodeModule_ok (t : IntType) (b : BitVec t.width) :
    ∃ bs, encodeModule? (constModule (.num (.int t)) (.intConst t b)) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode.encodeModule_ok t b

theorem intConstModule_withinLocalsLimit (t : IntType) (b : BitVec t.width) :
    Binary.Core.WithinLocalsLimit (constModule (.num (.int t)) (.intConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode.withinLocalsLimit t b

/-- The encoder's own bytes decode back as the module. -/
theorem decode_constI64_of_encoded (b : BitVec 64) {bs : List UInt8}
    (henc : encodeModule? (constI64 b) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode.decode_constI64_of_encoded b henc

/-- **Bytes, source and compile for the `i64` constant**, every stage named, no premise. -/
theorem constI64_bytes_source_compile (b : BitVec 64) :
    ∃ bs ls lc, encodeModule? (constI64 b) = .ok bs ∧
      Decompile.Convert.decompileBytes ⟨bs.toArray⟩ =
        .ok (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) ∧
      Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) =
        .ok (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")) ∧
      parseString (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")) =
        .ok (constI64AstAt b ls lc) ∧
      Decompile.RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) ∧
      (Decompile.RoundTrip.compileCore (constI64AstAt b ls lc) >>= encodeModule?) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode.constI64_bytes_source_compile b

end Silmaril.Wasm.Wax.Full.Decompile.Param
