module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamUntypedGlobalParse

/-! # Global definitions without an explicit type: production `moduleField` cursors

This is the token-level parser cursor for `let|const x = e;`, where the global has no `: valtype`.
The text-level round trip is a separate topic.

**Production boundary.** Both production sides support the form:
* `Parse.definition` reads the type with `accept .colon` and gives `none` when it is absent. That
  parser transcribes upstream Wax `v0.3.0` `parser.mly`, commit `a7cd5b17`.
* `Render.field` omits the `: T` when the type is `none`.
* `moduleField` sends a field that starts with `let`/`const` to `attrList`/`definition`, exactly as
  for the typed global.

**Results.**
* `fieldCursor_untypedGlobal`: for any expression cursor `he : ExprCursor etoks ce et`, production
  `moduleField` reads `[let|const, ident x, =] ++ etoks ++ [;]`, at any fuel `≥ ce + 2` and
  whatever follows, to `.global x isMut none et []` up to locations.
* `untypedGlobalSeg_ok`: the segment is `FieldSeg.Ok`, so it composes with every other segment
  through `FieldSeqParse.parseTokens_fieldSeq`.
* `untypedI32GlobalSeg_ok` and `untypedI64GlobalSeg_ok`: the instances for the decompiler's
  `i32` and `i64` literals. They reuse #9438's and #9442's literal cursors.

**Bounds.** No attributes. Token level only: no lexer or render statement is made here.
No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- **The untyped global cursor.** Production `moduleField` reads `let|const x = e;` for any
expression cursor `e`. -/
theorem fieldCursor_untypedGlobal {isMut : Bool} {x : String} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (untypedGlobalToks isMut x etoks) (ce + 2) (untypedGlobalTarget isMut x et) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.fieldCursor_untypedGlobal he

/-- The untyped global is an `Ok` field segment. -/
theorem untypedGlobalSeg_ok {isMut : Bool} {x : String} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) (hce : ce ≤ 64 * etoks.length) :
    (untypedGlobalSeg isMut x etoks ce et).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.untypedGlobalSeg_ok he hce

/-- The untyped global with the decompiler's `i32` literal is an `Ok` field segment. -/
theorem untypedI32GlobalSeg_ok (isMut : Bool) (x : String) (b : BitVec 32) :
    (untypedI32GlobalSeg isMut x b).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.untypedI32GlobalSeg_ok isMut x b

/-- The untyped global with the decompiler's `i64` literal is an `Ok` field segment. -/
theorem untypedI64GlobalSeg_ok (isMut : Bool) (x : String) (b : BitVec 64) :
    (untypedI64GlobalSeg isMut x b).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.untypedI64GlobalSeg_ok isMut x b

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse
