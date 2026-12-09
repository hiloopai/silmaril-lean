module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFnRoundTrip

/-! # A defined function in the end-to-end source round trip

This adds the first *function definition* to the mixed-field round trip (production
`Render.render` → `lex` → `parseString`, #9422, #9438 and #9442). The field is the exported
constant `i32` function
```
#[export = "name"]
fn f_i: t_0() -> i32 {
    <lit>;
}
```
with `<lit>` the decompiler's `i32` literal for `b`. It holds for any export name (escaped bytes
included), any index `i`, every `b : BitVec 32` and both signs.

All three ingredients were already on main and are reused read-only:
* render: `ManyRender.field_constFn`;
* lexer: `LexInt.ManyConst.seg_field`, which is already context-free (any prefix and suffix), and
  `field_ascii`;
* parser: `FieldSeqParse.constFnSeg_ok`, from `ManyParse.moduleField_fieldKinds`.

No prerequisite cursor was missing.

* `textSeg_constFn`, `fieldRT_constFn`: the field's lexer segment and full `FieldRT` contract.
* `parseString_render_mixedFn`: any interleaving of function imports, global imports, `i32`/`i64`
  constant globals and these functions round-trips through production render and `parseString`,
  up to locations.

**Bounds and gaps.**
* The body is a single `i32` literal, and the type use is `t_0` with signature `() -> i32`.
* The `type t_0 = fn() -> i32;` field is not a `FieldRT` yet: its lexer segment
  (`ManyConst.seg_type`) is stated only at text offset `0`, not in context-free form. The
  structural round trip here does not need it; a module that also declares the type needs that
  segment generalized.
* Not covered: non-constant bodies, parameters and non-`i32` results.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

/-- The rendered exported constant function is a context-free lexer segment. -/
theorem textSeg_constFn (i : Nat) (name : String) (b : BitVec 32) :
    TextSeg (fnFieldText i (Literal.intSpelling b) name) (fieldKinds i name b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.textSeg_constFn i name b

/-- **The round-trip contract of the exported constant `i32` function.** -/
theorem fieldRT_constFn (i : Nat) (name : String) (b : BitVec 32) :
    FieldRT (constFnSeg i name b) (fnFieldText i (Literal.intSpelling b) name) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.fieldRT_constFn i name b

/-- **Imports, constant globals and constant functions** round-trip through production render
and parse. -/
theorem parseString_render_mixedFn (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i64GlobalSeg isMut g b, i64GlobalText isMut g b)) ∨
      (∃ i name b, p = (constFnSeg i name b, fnFieldText i (Literal.intSpelling b) name))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.parseString_render_mixedFn rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4 | h5
      · exact .inl (.inl (.inl h1))
      · exact .inl (.inl (.inr (.inl h2)))
      · exact .inl (.inl (.inr (.inr h3)))
      · exact .inl (.inr h4)
      · exact .inr h5)

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip
