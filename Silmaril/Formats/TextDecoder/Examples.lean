module

public import Silmaril.Formats.TextDecoder.Partial.Thms
public import Silmaril.Formats.TextDecoder.Char.Thms
public import Silmaril.Formats.TextDecoder.Coverage.Thms
public import Silmaril.Formats.TextDecoder.Instances.Thms
public import Silmaril.Formats.TextDecoder.String.Thms
public import Silmaril.Formats.TextDecoder.Bytes.Thms
public import Silmaril.Formats.TextDecoder.Pipeline.Thms
public import Silmaril.Formats.TextDecoder.Subcategory.Thms

/-!
# Text decoder regression examples

Executable and proof regressions for `Silmaril.Formats.TextDecoder`, and the
single module that imports the whole topic.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder.Examples

open Silmaril.Formats.TextDecoder CategoryTheory

/-! ## Character decoders compute -/

example : natChar 0x41 = some 'A' := by decide
example : natChar 0xD800 = none := by decide
example : natChar 0x110000 = none := by decide
example : uint16Char 0xDFFF = none := by decide
example : uint32Char 0x1F600 = some '😀' := by decide
example : uint8Latin1 0xE9 = 'é' := by decide
example : asciiByte 0xE9 = none := by decide
example : ascii7 0x7E = '~' := by decide
example : bitVecChar 21 0x20AC = some '€' := by decide
example : utf8Codeword [0xE2, 0x82, 0xAC] = some '€' := by decide
example : utf8Codeword [0x41, 0x42] = none := by decide
example : utf8Codeword [0xC0, 0x80] = none := by decide
example : singletonToken "x" = some 'x' := by decide
example : singletonToken "xy" = none := by decide
example : nulAlias 0 = nulAlias 1 := by decide

/-! ## Coverage -/

example : CoversNul (some ∘ uint8Latin1) := coversNul_uint8Latin1
example : ¬ CoversNul asciiByte → False := fun h => h ⟨0, by decide⟩
example : DenseBelow (codes natChar) 0xD800 := denseBelow_codes_natChar
example : ¬ DenseBelow (codes natChar) 0xD801 := not_denseBelow_codes_natChar
example : HasRun (codes natChar) 0xD800 := hasRun_of_denseBelow denseBelow_codes_natChar
example : DenseBelowExceptZero (codes asciiByte) 128 := by
  rw [codes_asciiByte]
  exact fun _ hn => hn.2
example : CoversCodeRange uint32Char 0 0x10FFFF := fun c _ => coversAllChars_uint32Char c
example : CoversText asciiByte "hello" := by
  intro c hc
  rw [char_mem_covered_iff, codes_asciiByte, Set.mem_Iio]
  revert c
  decide
example : UniqueRep nulAlias 'A' := uniqueRep_nulAlias (by decide)
example : ¬ UniqueRep nulAlias (Char.ofNat 0) := not_uniqueRep_nul

/-! ## Orders, lattices and the diagram -/

example : PDec.of asciiByte ≤ PDec.of (some ∘ uint8Latin1) := asciiByte_extends_latin1
example : (⊥ : Set.Iic (PDec.of utf8Dec)) ≤ asciiBelowUtf8 := bot_le
example : asciiBelowUtf8 ≤ ⊤ := le_top
example : PDec.of asciiDec < PDec.of utf8Dec := asciiDec_lt_utf8Dec
example : IsMax (PDec.of latin1Dec) := isMax_latin1Dec
example : ¬ ∃ u : ByteTextOrder, PDec.of utf8Dec ≤ u ∧ PDec.of latin1Dec ≤ u :=
  no_common_extension_utf8_latin1
example : ¬ (graph utf8Dec ⊔ graph latin1Dec).Functional := not_functional_sup_utf8_latin1
example : (ascii7ToLatin1 ≫ 𝟙 latin1Inj) = ascii7ToLatin1 := Category.comp_id _
example : Subsingleton (ascii7Inj ⟶ latin1Inj) := inferInstance
example : (latin1ToUInt32 ≫ uint32ToNat).ren (0xE9 : UInt8) = (0xE9 : ℕ) := rfl
example : IsEmpty ((⟨UInt8, asciiByte⟩ : PCharDecoder) ⟶ totalToPartial.obj latin1CharDec) :=
  isEmpty_asciiByte_hom_latin1
example : onBytes utf8Dec (Formats.Bytes.ofList [0x41]) = some "A" := by
  rw [onBytes_ofList]; decide

/-! ## Concatenation -/

example : concat abCode [0, 1] = "ab" := by decide
example : concat (fun c : Char => String.singleton c) ['h', 'i'] = "hi" := by decide
example : ¬ Function.Injective (concat abCode) := not_injective_concat_abCode
example : Function.Injective (concat fun c : Char => String.singleton c) :=
  concat_injective_of_char Function.injective_id
example : ((concatFunctor String).obj ⟨Fin 3, abCode⟩).dec [(2 : Fin 3), (0 : Fin 3)] = "aba" := by decide

/-! ## End-to-end pipelines -/

example : (charsToText.obj latin1CharDec).obj.dec ([0x48, 0xE9] : List UInt8) = "Hé" :=
  (charsToText_dec latin1CharDec ([0x48, 0xE9] : List UInt8)).trans (by decide)
example : ((charsToUtf8.obj latin1CharDec).obj.dec ([0xE9] : List UInt8)).toList = [0xC3, 0xA9] :=
  (charsToUtf8_dec latin1CharDec ([0xE9] : List UInt8)).trans (by decide)
example : (partialCharsToText.obj natCharDec).dec ([0x41, 0x42] : List ℕ) = some "AB" := by
  decide
example : (partialCharsToText.obj natCharDec).dec ([0x41, 0xD800] : List ℕ) = none :=
  (partialCharsToText_eq_none_iff natCharDec ([0x41, 0xD800] : List ℕ)).mpr
    ⟨(0xD800 : ℕ), List.Mem.tail _ (List.Mem.head _), by decide⟩

/-! ## Subcategories of `PCharDecoder` -/

example : (ObjectProperty.ιOfLE (inf_le_left : IsTotalP ⊓ IsInjOnSuccess ≤ IsTotalP)).Full :=
  inferInstance
example : injToTotalInjP.Full := inferInstance
example : injToTotalInjP.Faithful := inferInstance
example : IsTotalP ⊓ IsInjOnSuccess < IsTotalP := totalInj_lt_total

end Silmaril.Formats.TextDecoder.Examples
