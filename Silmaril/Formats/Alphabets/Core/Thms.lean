module

public import Silmaril.Formats.Alphabets.Core.Defs
public import Silmaril.Formats.TextDecoder.Char.Thms
public import Silmaril.Formats.TextDecoder.Coverage.Thms
public import Silmaril.Formats.TextDecoder.Pipeline.Thms
public import Silmaril.Formats.TextDecoder.String.Thms
import Silmaril.Proofs.Formats.Alphabets.Core
import Silmaril.Proofs.Formats.Alphabets.Decoders

/-!
# Laws of ordered and graphemic alphabets

* Lookup is exact: `index?` is the inverse of `get` (`Ordered.index?_eq_some_iff`), and
  text decoding is the inverse of spelling (`Ordered.decode?_eq_some_iff`).
* Membership and coverage reflect into the coverage predicates of
  `Silmaril.Formats.TextDecoder`: `Ordered.covered_toPChar`, `Ordered.coversText_iff`
  and `Ordered.coversCodeRange_of_coversRange`.
* Injective decoder objects `Ordered.toInj` and `Graphemic.toInj`, with renamings for an
  inclusion of inventories (`Ordered.sub`, `Graphemic.sub`) and for a table that extends
  another (`Ordered.prefixHom`).
* `charsToText` applied to an alphabet decoder spells positions as `Ordered.encode`
  does (`Ordered.charsToText_dec`).
* Greedy segmentation is sound: the items it returns spell the input
  (`Graphemic.spell_of_segment?`). As decoder objects, `Graphemic.textDec` is
  `concatHomFunctor` applied to the item decoder, and the partial decoder
  `Graphemic.segmentDec` (text to item lists) is a section of it
  (`Graphemic.textDec_segmentDec`). The same holds for `Ordered.decodeDec` and
  `charsToText`.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets

open CategoryTheory Silmaril.Formats.TextDecoder

namespace Ordered

variable (A B : Ordered)

theorem get_injective : Function.Injective A.get :=
  Silmaril.Proofs.Formats.Alphabets.Core.Ordered.get_injective A

theorem index?_eq_some_iff {c : Char} {i : Fin A.size} : A.index? c = some i ↔ A.get i = c :=
  Silmaril.Proofs.Formats.Alphabets.Core.Ordered.index?_eq_some_iff A

@[simp] theorem index?_get (i : Fin A.size) : A.index? (A.get i) = some i :=
  (A.index?_eq_some_iff).mpr rfl

theorem index?_eq_none_iff {c : Char} : A.index? c = none ↔ c ∉ A.symbols :=
  Silmaril.Proofs.Formats.Alphabets.Core.Ordered.index?_eq_none_iff A

theorem mem_symbols_iff {c : Char} : c ∈ A.symbols ↔ ∃ i, A.get i = c :=
  Silmaril.Proofs.Formats.Alphabets.Core.Ordered.mem_symbols_iff A

theorem get_mem (i : Fin A.size) : A.get i ∈ A.symbols := (A.mem_symbols_iff).mpr ⟨i, rfl⟩

theorem mem_iff {c : Char} : A.mem c = true ↔ c ∈ A.symbols := List.contains_iff_mem

theorem covers_iff {s : String} : A.covers s = true ↔ ∀ c ∈ s.toList, c ∈ A.symbols := by
  simp [Ordered.covers, A.mem_iff]

/-- Decoding a text gives the positions that spell it. -/
theorem decode?_eq_some_iff {s : String} {l : List (Fin A.size)} :
    A.decode? s = some l ↔ A.encode l = s :=
  Silmaril.Proofs.Formats.Alphabets.Core.Ordered.decode?_eq_some_iff A

@[simp] theorem decode?_encode (l : List (Fin A.size)) : A.decode? (A.encode l) = some l :=
  (A.decode?_eq_some_iff).mpr rfl

/-- Lookup through a cast of positions, the form used by the radix adapters. -/
theorem map_index?_eq_some_iff {n : Nat} (h : A.size = n) {c : Char} {i : Fin n} :
    (A.index? c).map (Fin.cast h) = some i ↔ A.get (i.cast h.symm) = c := by
  subst h
  simp [A.index?_eq_some_iff]

theorem index?_eq_none_of_mem {c : Char} (h : A.mem c = false) : A.index? c = none :=
  (A.index?_eq_none_iff).mpr fun hc => by simp [(A.mem_iff).mpr hc] at h

/-! ### Decoder objects -/

/-- The ordered alphabet as an injective total character decoder. -/
def toInj : InjCharDecoder := ⟨A.toCharDecoder, A.get_injective⟩

/-- The characters the alphabet decoder produces are its symbols. -/
theorem covered_toPChar : covered A.toPChar.dec = {c | c ∈ A.symbols} :=
  Silmaril.Proofs.Formats.Alphabets.Decoders.Ordered.covered_toPChar A

theorem coversText_iff {s : String} : CoversText A.toPChar.dec s ↔ A.covers s = true := by
  rw [A.covers_iff, CoversText, A.covered_toPChar]
  rfl

theorem coversNul_iff : CoversNul A.toPChar.dec ↔ Char.ofNat 0 ∈ A.symbols := by
  rw [CoversNul, A.covered_toPChar]
  rfl

/-- A checked range of code points is covered by the decoder. -/
theorem coversCodeRange_of_coversRange {lo hi : Nat} (h : A.coversRange lo hi = true) :
    CoversCodeRange A.toPChar.dec lo hi :=
  Silmaril.Proofs.Formats.Alphabets.Decoders.Ordered.coversCodeRange_of_coversRange A h

/-- A symbol outside the code range witnesses that the range is not covered. -/
theorem not_coversCodeRange {lo hi : Nat} {c : Char} (hc : c.toNat ∈ Set.Icc lo hi)
    (hn : A.mem c = false) : ¬ CoversCodeRange A.toPChar.dec lo hi :=
  Silmaril.Proofs.Formats.Alphabets.Decoders.Ordered.not_coversCodeRange A hc hn

@[simp] theorem valueDec_get (i : Fin A.size) : A.valueDec.dec (A.get i) = some i.val := by
  simp [Ordered.valueDec]

/-- The text pipeline `charsToText` on the alphabet decoder spells positions as `encode`
does, so `decode?` is a section of the pipeline. -/
theorem charsToText_dec (l : List (Fin A.size)) :
    (charsToText.obj A.toCharDecoder).obj.dec l = A.encode l :=
  (TextDecoder.charsToText_dec A.toCharDecoder l).trans rfl

theorem charsToText_decode? {s : String} {l : List (Fin A.size)} (h : A.decode? s = some l) :
    (charsToText.obj A.toCharDecoder).obj.dec l = s :=
  (A.charsToText_dec l).trans ((A.decode?_eq_some_iff).mp h)

/-- Decoding as a partial decoder from text to position lists. -/
def decodeDec : Decoder (Option (List (Fin A.size))) := ⟨String, A.decode?⟩

/-- `decodeDec` is a section of `charsToText`, and it rejects exactly the texts that
`charsToText` does not produce. -/
theorem charsToText_decodeDec {s : String} {l : List (Fin A.size)} :
    A.decodeDec.dec s = some l ↔ (charsToText.obj A.toCharDecoder).obj.dec l = s := by
  rw [A.charsToText_dec]
  exact A.decode?_eq_some_iff

/-! ### Renamings -/

/-- An inclusion of inventories renames each position to the position of the same symbol. -/
def subRen (h : A.Sub B) (i : Fin A.size) : Fin B.size :=
  (B.index? (A.get i)).get (Option.isSome_iff_exists.mpr
    ((B.mem_symbols_iff.mp (h _ (A.get_mem i))).imp fun _ hj => (B.index?_eq_some_iff).mpr hj))

theorem get_subRen (h : A.Sub B) (i : Fin A.size) : B.get (A.subRen B h i) = A.get i :=
  (B.index?_eq_some_iff).mp (Option.some_get _).symm

/-- An inclusion of inventories as a renaming of character decoders. -/
def sub (h : A.Sub B) : A.toCharDecoder ⟶ B.toCharDecoder :=
  ⟨A.subRen B h, A.get_subRen B h⟩

/-- The same renaming between injective decoders; it is the only one
(`Silmaril.Formats.TextDecoder.subsingleton_hom`). -/
def subInj (h : A.Sub B) : A.toInj ⟶ B.toInj := ObjectProperty.homMk (A.sub B h)

theorem size_le_of_prefix (h : A.symbols <+: B.symbols) : A.size ≤ B.size :=
  h.length_le

/-- When `B` extends the table of `A`, positions rename by `Fin.castLE`. -/
def prefixHom (h : A.symbols <+: B.symbols) : A.toCharDecoder ⟶ B.toCharDecoder :=
  ⟨Fin.castLE (A.size_le_of_prefix B h), fun i => (h.getElem i.isLt).symm⟩

/-- A renaming exists exactly when the inventories are included. -/
theorem nonempty_hom_iff : Nonempty (A.toCharDecoder ⟶ B.toCharDecoder) ↔ A.Sub B :=
  Silmaril.Proofs.Formats.Alphabets.Decoders.Ordered.nonempty_hom_iff A B

end Ordered

namespace Graphemic

variable (A B : Graphemic)

theorem get_injective : Function.Injective A.get :=
  Silmaril.Proofs.Formats.Alphabets.Core.Graphemic.get_injective A

theorem index?_eq_some_iff {s : String} {i : Fin A.size} : A.index? s = some i ↔ A.get i = s :=
  Silmaril.Proofs.Formats.Alphabets.Core.Graphemic.index?_eq_some_iff A

@[simp] theorem index?_get (i : Fin A.size) : A.index? (A.get i) = some i :=
  (A.index?_eq_some_iff).mpr rfl

theorem get_mem (i : Fin A.size) : A.get i ∈ A.items := List.get_mem _ _

theorem mem_items_iff {s : String} : s ∈ A.items ↔ ∃ i, A.get i = s := by
  rw [List.mem_iff_get]
  rfl

theorem mem_iff {s : String} : A.mem s = true ↔ s ∈ A.items := List.contains_iff_mem

theorem get_ne_empty (i : Fin A.size) : A.get i ≠ "" :=
  Silmaril.Proofs.Formats.Alphabets.Core.Graphemic.get_ne_empty A i

/-- Greedy segmentation is sound: the segments spell the input. -/
theorem spell_of_segment? {s : String} {l : List (Fin A.size)} (h : A.segment? s = some l) :
    A.spell l = s := by
  rw [Graphemic.spell, Silmaril.Proofs.Formats.Alphabets.Core.Graphemic.segmentAux_sound A _ _ _ h,
    String.ofList_toList]

/-- Item lists as a homomorphic text decoder: concatenate the items. -/
def textDec : ListHomDecoder String := (concatHomFunctor String).obj A.toStrDecoder

theorem textDec_dec (l : List (Fin A.size)) : A.textDec.obj.dec l = A.spell l :=
  Silmaril.Proofs.Formats.Alphabets.Decoders.Graphemic.concat_get_eq_spell A l

/-- Greedy segmentation as a partial decoder from text to item lists. -/
def segmentDec : Decoder (Option (List (Fin A.size))) := ⟨String, A.segment?⟩

/-- Segmentation is a section of the text decoder: the segments decode to the input. -/
theorem textDec_segmentDec {s : String} {l : List (Fin A.size)}
    (h : A.segmentDec.dec s = some l) : A.textDec.obj.dec l = s :=
  (A.textDec_dec l).trans (A.spell_of_segment? h)

/-- The graphemic alphabet as an injective string decoder. -/
def toInj : InjDecoder String := ⟨A.toStrDecoder, A.get_injective⟩

/-- An inclusion of inventories renames each position to the position of the same item. -/
def subRen (h : A.Sub B) (i : Fin A.size) : Fin B.size :=
  (B.index? (A.get i)).get (Option.isSome_iff_exists.mpr
    ((B.mem_items_iff.mp (h _ (A.get_mem i))).imp fun _ hj => (B.index?_eq_some_iff).mpr hj))

theorem get_subRen (h : A.Sub B) (i : Fin A.size) : B.get (A.subRen B h i) = A.get i :=
  (B.index?_eq_some_iff).mp (Option.some_get _).symm

/-- An inclusion of inventories as a renaming of string decoders. -/
def sub (h : A.Sub B) : A.toStrDecoder ⟶ B.toStrDecoder := ⟨A.subRen B h, A.get_subRen B h⟩

/-- The same renaming between injective string decoders. -/
def subInj (h : A.Sub B) : A.toInj ⟶ B.toInj := ObjectProperty.homMk (A.sub B h)

/-- The items of `ofOrdered O` are the one-character strings of the symbols. -/
@[simp] theorem ofOrdered_items (O : Ordered) :
    (ofOrdered O).items = O.symbols.map Char.toString := rfl

end Graphemic

end Silmaril.Formats.Alphabets
