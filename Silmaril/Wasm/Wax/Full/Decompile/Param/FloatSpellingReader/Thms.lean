module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
public import Silmaril.Wasm.Tools.Wast.Json.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Wasm.Text.ValuesExamplesLemmas
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatSpellingReader

/-! # The production float readers on the decompiler's float spelling, both widths

The interface below is shared and has no premise. For **any** `t : FloatType` and **any**
`b : BitVec t.width`, `spelling t b` is the decompiler's float text: the sign
(`floatNeg`) and the magnitude (`floatMag`), combined by `signedText`. That covers both widths
and every bit pattern: signed zeros, subnormals, normals, infinities and every NaN sign and
payload.

* `fn`: the WebAssembly text relation `Text.FN t (spelling t b).toList b`, in one theorem. It
  merges the zero, nonfinite and finite cases (`NumZero`, `NumNonfinite`, `NumFinite`).
* `floatLitFast`: `Tools.Wast.floatLitFast?` returns `b`.
* `fnCands_head`, `fnCands_mem`: the candidate list of the text decision procedure has `b` as its
  head, and contains it. `fnCands_head_of` is the general step: any `FN` fact gives the head,
  because `FN` is functional.
* **Exact production readers:**
  * `parseFloat`: Binaryen's `Wat.parseFloat? t (.atom (.sym (spelling t b))) = some b`;
  * `sourceFloat`: the source parser's `Wat.Source.float?` returns `b`;
  * `floatBits`: Wax's resolver `Resolve.floatBits` returns `b.toNat`. This is
    `NumFinite.floatBits_decompiled`, restated under the common name.

These are reader facts only. Nothing here concerns elaboration, lowering, templates or a
particular module. Printer and lexer facts (plain word, width, `classify`) are staged
separately.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Text

/-- The decompiler's text of the float with bits `b`. -/
abbrev spelling (t : FloatType) (b : BitVec t.width) : String :=
  signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
    (floatMag (exponBits t) (signifBits t) b.toNat)

theorem fn (t : FloatType) (b : BitVec t.width) : FN t (spelling t b).toList b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.fn t b

theorem floatLitFast (t : FloatType) (b : BitVec t.width) :
    Tools.Wast.floatLitFast? t (spelling t b) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.floatLitFast t b

theorem fnCands_head_of {t : FloatType} {s : String} {b : BitVec t.width} (h : FN t s.toList b) :
    (ValuesExamples.fnCands t s.toList).head? = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.fnCands_head_of h

theorem fnCands_head (t : FloatType) (b : BitVec t.width) :
    (ValuesExamples.fnCands t (spelling t b).toList).head? = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.fnCands_head t b

theorem fnCands_mem (t : FloatType) (b : BitVec t.width) :
    b ∈ ValuesExamples.fnCands t (spelling t b).toList :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.fnCands_mem t b

/-- **Binaryen's production WAT float reader** on the decompiler's spelling. -/
theorem parseFloat (t : FloatType) (b : BitVec t.width) :
    Binaryen.Toolkit.Wat.parseFloat? t (.atom (.sym (spelling t b))) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.parseFloat t b

/-- **The source parser's production float step** on the decompiler's spelling. -/
theorem sourceFloat (t : FloatType) (b : BitVec t.width) :
    (Binaryen.Toolkit.Wat.Source.float? t (.atom (.sym (spelling t b)))).map Subtype.val =
      some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.sourceFloat t b

/-- **Wax's resolver** on the decompiler's spelling (`NumFinite.floatBits_decompiled`). -/
theorem floatBits (t : FloatType) (b : BitVec t.width) :
    Resolve.floatBits t (spelling t b) = .ok b.toNat :=
  floatBits_decompiled t b

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader
