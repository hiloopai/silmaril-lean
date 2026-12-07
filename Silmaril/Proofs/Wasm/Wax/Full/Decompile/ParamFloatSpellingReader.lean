module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Wasm.Text.ValuesExamplesLemmas
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumFinite

@[expose] public section

/-! # Proofs: the production float readers on the decompiler's spelling, both widths -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Text

/-- The decompiler's text of the float with bits `b`. -/
abbrev spelling (t : FloatType) (b : BitVec t.width) : String :=
  signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
    (floatMag (exponBits t) (signifBits t) b.toNat)

theorem floatLitFast (t : FloatType) (b : BitVec t.width) :
    Tools.Wast.floatLitFast? t (spelling t b) = some b :=
  NumFinite.floatLitFast_all (t := t) (b := b)

theorem fn (t : FloatType) (b : BitVec t.width) : FN t (spelling t b).toList b :=
  Tools.Wast.floatLitFast?_sound (floatLitFast t b)

theorem fnCands_head_of {t : FloatType} {s : String} {b : BitVec t.width} (h : FN t s.toList b) :
    (ValuesExamples.fnCands t s.toList).head? = some b := by
  have hm := ValuesExamples.fn_iff.mp h
  have hu : ∀ x ∈ ValuesExamples.fnCands t s.toList, x = b :=
    fun x hx => Core.fn_functional (ValuesExamples.fn_iff.mpr hx) h
  generalize ValuesExamples.fnCands t s.toList = l at hm hu ⊢
  cases l with
  | nil => simp at hm
  | cons x xs => simp [hu x List.mem_cons_self]

theorem fnCands_head (t : FloatType) (b : BitVec t.width) :
    (ValuesExamples.fnCands t (spelling t b).toList).head? = some b :=
  fnCands_head_of (fn t b)

theorem fnCands_mem (t : FloatType) (b : BitVec t.width) :
    b ∈ ValuesExamples.fnCands t (spelling t b).toList :=
  ValuesExamples.fn_iff.mp (fn t b)

theorem parseFloat (t : FloatType) (b : BitVec t.width) :
    Binaryen.Toolkit.Wat.parseFloat? t (.atom (.sym (spelling t b))) = some b :=
  fnCands_head t b

theorem sourceFloat (t : FloatType) (b : BitVec t.width) :
    (Binaryen.Toolkit.Wat.Source.float? t (.atom (.sym (spelling t b)))).map Subtype.val =
      some b := by
  simp [Binaryen.Toolkit.Wat.Source.float?, fnCands_head t b, fnCands_mem t b]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader
