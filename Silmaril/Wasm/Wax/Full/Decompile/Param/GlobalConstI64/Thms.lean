module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Source

@[expose] public section

/-! # Decompiling, rendering and parsing one immutable `i64` constant global

The `i64` companions of `GlobalConst` (#8919), `GlobalConstSource`, `GlobalConstParse`,
`GlobalConstSourceFull` and `GlobalConstLocated`, for every `b : BitVec 64`, both signs and the
signed minimum included, with no premise:
* `decompile_gConstI64`: production `Convert.decompile (gConstI64 b) = .ok (gConstI64Ast b)`;
* `gConstI64_encode_decompileBytes`, `gConstI64_decompileBytes_of_encodes`,
  `gConstI64_decompileBytes_of_decode`: the encoder succeeds, and its bytes, any bytes in the
  binary grammar of the module, and any bytes the decoder reads to it decompile to
  `gConstI64Ast b`;
* `render_gConstI64Ast`: production `Render.render` gives `gConstI64Text b`;
* `parseTokens_gConstI64Toks`: the production parser on the template's token stream returns a
  module `SameUpToLoc` `gConstI64Ast b`. The lexer step is `LexInt.lex_gConstI64Text`;
* `sourcePrefix_gConstI64_located`: the production source prefix (decompile, render,
  `parseString`) is the located template `gConstI64AstAt b ls gl` for some locations.

The decompiled initializer is the unascribed literal: `const g_0: i64 = <digits>;`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the immutable `i64` constant-global module, for every `b`. -/
theorem decompile_gConstI64 (b : BitVec 64) :
    Convert.decompile (gConstI64 b) = .ok (gConstI64Ast b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.decompile_gConstI64 b

/-- The module is valid, as production's input stage accepts it. -/
theorem gConstI64_valid (b : BitVec 64) : Validation.ModuleValid (gConstI64 b) :=
  valid_of_decompile (decompile_gConstI64 b)

theorem gConstI64_withinLocalsLimit (b : BitVec 64) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (gConstI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.withinLocalsLimit b

/-- The production encoder succeeds on the module, for every `b`. -/
theorem gConstI64_encode_ok (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.encodeModule_ok b

/-- **Encoder bytes to `decompileBytes`**, for every `b`. -/
theorem gConstI64_encode_decompileBytes (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (gConstI64Ast b) :=
  (gConstI64_encode_ok b).imp fun _ he =>
    ⟨he, decompileBytes_of_encoded_decompile (decompile_gConstI64 b)
      (gConstI64_withinLocalsLimit b) he⟩

/-- Any bytes in the binary grammar of the module decompile to its AST. -/
theorem gConstI64_decompileBytes_of_encodes (b : BitVec 64) {bs : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bs.data.toList (gConstI64 b)) :
    Convert.decompileBytes bs = .ok (gConstI64Ast b) :=
  decompileBytes_of_encodes_decompile (decompile_gConstI64 b) (gConstI64_withinLocalsLimit b) he

/-- Any bytes the decoder reads to the module decompile to its AST. -/
theorem gConstI64_decompileBytes_of_decode (b : BitVec 64) {bs : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bs = .ok (gConstI64 b)) :
    Convert.decompileBytes bs = .ok (gConstI64Ast b) :=
  decompileBytes_of_decode_decompile hd (decompile_gConstI64 b)

/-- **Render equation**, every literal. -/
theorem render_gConstI64Ast (b : BitVec 64) :
    Render.render (gConstI64Ast b) = .ok (gConstI64Text b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.render_gConstI64Ast b

/-- **The parser boundary**, every literal. -/
theorem parseTokens_gConstI64Toks (b : BitVec 64) :
    ∃ p, parseTokens (gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
      SameUpToLoc p (gConstI64Ast b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.parse_gConstI64 b

/-- At `Loc.dummy` everywhere, the located template is the decompiled AST. -/
theorem gConstI64AstAt_dummy (b : BitVec 64) : gConstI64AstAt b .dummy .dummy = gConstI64Ast b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.gConstI64AstAt_dummy b

/-- Every module `SameUpToLoc` the decompiled AST is the located template. -/
theorem gConstI64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (gConstI64Ast b)) : ∃ ls gl, p = gConstI64AstAt b ls gl :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.gConstI64AstAt_of_sameUpToLoc b h

/-- The production parse of the rendered text is the located template. -/
theorem parseString_gConstI64Text (b : BitVec 64) :
    ∃ ls gl, parseString (gConstI64Text b) = .ok (gConstI64AstAt b ls gl) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.parse_located b

/-- **The located production source prefix**, every literal. -/
theorem sourcePrefix_gConstI64_located (b : BitVec 64) :
    ∃ ls gl, RoundTrip.sourcePrefix (gConstI64 b) = .ok (gConstI64AstAt b ls gl) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source.sourcePrefix_located b

end Silmaril.Wasm.Wax.Full.Decompile.Param
