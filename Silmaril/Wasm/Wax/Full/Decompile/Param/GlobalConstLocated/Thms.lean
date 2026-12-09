module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSourceFull.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstLocated

/-! # The parsed immutable `i32` global-read module is the located template

These are premise-free equations about ASTs, for every `b : BitVec 32`. They are the global-read
analogue of #8936's `ParseI64`.
* `gConstAstAt_dummy`: at `Loc.dummy` everywhere, the located template is `gConstAst b`.
* `gConstAstAt_of_reloc`: a module whose `Loc.dummy` relocation is the template is
  `gConstAstAt b ls gl` for some `ls` and `gl`.
* `gConstAstAt_of_sameUpToLoc`: so is every module `SameUpToLoc` `gConstAst b`.
* `sourcePrefix_gConstI32_located`: the production source prefix (decompile, render, parse) of
  `gConstI32 b` is `gConstAstAt b ls gl` for some `ls` and `gl`. This composes #8934.

The proofs use the merged `ConstReloc` inversions, plus two local ones: the `.get` body node, and
the global initializer literal. The `.global` field is inverted inline. No lowering, resolve,
elaboration or byte claim is made, and no premise is added. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem gConstAstAt_dummy (b : BitVec 32) : gConstAstAt b .dummy .dummy = gConstAst b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.gConstAstAt_dummy b

theorem gConstAstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = gConstAstAt b .dummy .dummy) :
    ∃ ls gl, p = gConstAstAt b ls gl :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.gConstAstAt_of_reloc b H

theorem gConstAstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (gConstAst b)) : ∃ ls gl, p = gConstAstAt b ls gl :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.gConstAstAt_of_sameUpToLoc b h

/-- **The located production source prefix**, every literal. -/
theorem sourcePrefix_gConstI32_located (b : BitVec 32) :
    ∃ ls gl, RoundTrip.sourcePrefix (gConstI32 b) = .ok (gConstAstAt b ls gl) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.sourcePrefix_located b

/-- Recover all literal spans independently of the containing module. -/
theorem intLitAt_of_reloc (b : BitVec 32) {l : Loc} {i : Instr Loc}
    (h : relocInstr l i = intLitAt b Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li, i = intLitAt b lo lop li :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.lit_inv b h

end Silmaril.Wasm.Wax.Full.Decompile.Param
