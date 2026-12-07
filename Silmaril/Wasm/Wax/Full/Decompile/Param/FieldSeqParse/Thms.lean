module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFieldSeqParse

/-! # Production `parseTokens` over any sequence of module-field cursors

Each module-level parse proof on main re-derives the production `fieldList` loop for one fixed
field shape. This topic proves the loop once, for any sequence of fields that have cursors.

* `parseTokens_fieldSeq`: let the token kinds be `segsToks segs ++ [.eof]`, and let every
  segment be `FieldSeg.Ok`:
  * it starts with a non-`;` token that can start a field;
  * its fuel offset is at most `64` per token;
  * it has a `FieldCursor`.

  Then production `parseTokens` succeeds, and the parsed module relocates to
  `segs.map FieldSeg.target`. The token locations are arbitrary. There are no other
  conditions: no bound on the number of fields, and no distinct names (those belong to
  elaboration).
* `fieldCursor_global`, `fieldSeg_global_ok`: the global definition `let|const x : T = e;` (numeric
  `T`, no attributes) is a field cursor at fuel offset `ce + 2`, given an `ExprCursor` for `e`
  stopping at `;` at offset `ce`. It reads to `ModuleField.global x isMut (some T) e []`. It is
  `Ok` when `ce ≤ 64 * |e's tokens|`.
* Instances:
  * `exprCursor_float_signed`: the signed float `±mag` is an expression cursor at offset `4`;
  * `f64GlobalSeg_ok`: hence `let|const x: f64 = ±mag;` is an `Ok` segment;
  * `constFnSeg_ok`: the existing exported constant `i32` function cursor (`ManyParse`) is an `Ok`
    segment.
* `parseTokens_globalsFns`: any interleaving of those two field kinds parses. This shows the
  composition across field kinds.

**Scope and missing pieces.** Token level, up to locations. Not covered:
* attributes on globals, and untyped `let x = e;`;
* `import`, `memory`, `table`, `data` and `elem` fields, which have no cursors yet;
* the lexer step from rendered text, which belongs to the lexer lane.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **Production `parseTokens` over a field sequence.** -/
theorem parseTokens_fieldSeq {ts : Array LToken} {segs : List FieldSeg}
    (h : KL ts = segsToks segs ++ [.eof]) (hok : ∀ s ∈ segs, s.Ok) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.parseTokens_fieldSeq h hok

/-- The global definition `let|const x : T = e;` is a field cursor. -/
theorem fieldCursor_global {isMut : Bool} {x : String} {T : SType} {etoks : List Token}
    {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (globalToks isMut x T etoks) (ce + 2) (globalTarget isMut x T et) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.fieldCursor_global he

/-- The global definition is an `Ok` segment. -/
theorem fieldSeg_global_ok {isMut : Bool} {x : String} {T : SType} {etoks : List Token}
    {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et) (hce : ce ≤ 64 * etoks.length) :
    (globalSeg isMut x T etoks ce et).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.fieldSeg_global_ok he hce

/-- The signed float is an expression cursor stopping at `;`. -/
theorem exprCursor_float_signed (neg : Bool) (mag : String) :
    ExprCursor (floatSignedKinds neg mag) 4 (signedFloat neg mag) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.exprCursor_float_signed neg mag

/-- The `f64` global is an `Ok` segment. -/
theorem f64GlobalSeg_ok (isMut : Bool) (x : String) (neg : Bool) (mag : String) :
    (f64GlobalSeg isMut x neg mag).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.f64GlobalSeg_ok isMut x neg mag

/-- The exported constant `i32` function is an `Ok` segment. -/
theorem constFnSeg_ok (i : Nat) (name : String) (b : BitVec 32) : (constFnSeg i name b).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.constFnSeg_ok i name b

/-- **A mixed module**: any interleaving of `f64` globals and exported constant `i32` functions. -/
theorem parseTokens_globalsFns {ts : Array LToken} {segs : List FieldSeg}
    (hs : ∀ s ∈ segs, (∃ isMut x neg mag, s = f64GlobalSeg isMut x neg mag) ∨
      (∃ i name b, s = constFnSeg i name b))
    (h : KL ts = segsToks segs ++ [.eof]) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.parseTokens_globalsFns hs h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
