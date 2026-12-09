module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamParseI64

/-! # The parsed `i64` constant module is the located template

These are premise-free equations about ASTs only, for every `b : BitVec 64`, the signed minimum
included. They are the `i64` analogue of #8817's parse transport. The ascription location `lc`
is independent of the eleven `ConstLocs` slots.

* `cast_i64_inv`: a node relocating to `(v : i64)` with empty hints is `(v' : i64)` at some
  location, with empty hints, and `v'` relocates to `v`.
* `constI64AstAt_of_reloc`: a module whose `Loc.dummy` relocation is the template is
  `constI64AstAt b ls lc` for some `ls` and `lc`.
* `constI64AstAt_of_sameUpToLoc`: so is every module equal, up to locations, to the decompiled
  `constModuleAst .i64 (Convert.intLit .i64 b)`.
* `parseString_render_constI64_located`: the production parse of the rendered decompiled module
  is `constI64AstAt b ls lc` for some `ls` and `lc`.
* `sourcePrefix_constI64_located`: the production source prefix (decompile, render, parse) of
  `constI64 b` is `constI64AstAt b ls lc` for some `ls` and `lc`.

The proofs use the shared `ConstReloc` inversions and the merged `I64ModuleParse` theorems. No
elaboration, lowering, resolve, pipeline or byte claim is made.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem cast_i64_inv {l l' : Loc} {i v : Instr Loc}
    (H : relocInstr l i = .mk (.cast v (.ascribed .i64)) l' {}) :
    ∃ v' lc, i = .mk (.cast v' (.ascribed .i64)) lc {} ∧ relocInstr l v' = v :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64.cast_i64_inv H

theorem constI64AstAt_of_reloc (b : BitVec 64) {p : Module Loc}
    (H : relocModule Loc.dummy p = constI64AstAt b .dummy Loc.dummy) :
    ∃ ls lc, p = constI64AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64.constI64AstAt_of_reloc b H

theorem constI64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .i64 (Decompile.Convert.intLit .i64 b))) :
    ∃ ls lc, p = constI64AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64.constI64AstAt_of_sameUpToLoc b h

theorem parseString_render_constI64_located (b : BitVec 64) :
    ∃ s ls lc, Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) = .ok s ∧
      parseString s = .ok (constI64AstAt b ls lc) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64.parseString_render_constI64_located b

theorem sourcePrefix_constI64_located (b : BitVec 64) :
    ∃ ls lc, Decompile.RoundTrip.sourcePrefix (constI64 b) = .ok (constI64AstAt b ls lc) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ParseI64.sourcePrefix_constI64_located b

end Silmaril.Wasm.Wax.Full.Decompile.Param
