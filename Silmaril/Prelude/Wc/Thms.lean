module

public import Silmaril.Prelude.Wc.Defs
public import Silmaril.Prelude.KWBytes.Thms
import Silmaril.Proofs.Prelude.Wc.Basic
import Init.Omega

/-! # `wc` counts: agreement and concatenation

* `blank_eq_isSpace` and `spec_eq`: the reference agrees with the `ByteText` measures.
* `ofText_eq_spec`: the counts read from any `KWBytes` caches are the reference counts of its
  bytes.
* `spec_append` and `ofText_append`: the counts of a concatenation are the summed counts of
  its parts, minus one word when a word ends the left part and another starts the right part.
* `ofText_foldl`: text assembled from any list of chunks reports the reference counts of all
  their bytes.
-/

@[expose] public section

namespace Silmaril.Wc

/-- The listed blank bytes are the `ByteText` whitespace set. -/
theorem blank_eq_isSpace (b : UInt8) : blank b = ByteText.isSpace b :=
  Proofs.Prelude.Wc.blank_eq_isSpace b

/-- The reference counts in terms of the `ByteText` measures. -/
theorem spec_eq (bs : List UInt8) :
    spec bs = ⟨bs.count 0x0A, ByteText.wordCount bs, bs.length⟩ := by
  rw [← Proofs.Prelude.Wc.spec_words bs]; rfl

/-- The cached result is the reference result for the text's bytes. -/
theorem ofText_eq_spec (t : KWBytes) : ofText t = spec t.toBytes.toList := by
  rw [spec_eq, ofText, t.lfCount_eq, t.byteCount_eq, t.wordCount_eq]; rfl

@[simp] theorem spec_nil : spec [] = ⟨0, 0, 0⟩ := rfl

@[simp] theorem ofText_empty : ofText KWBytes.empty = ⟨0, 0, 0⟩ := rfl

/-- Counting a concatenation: newlines and bytes add, and words add except that a word ending
`xs` and a word starting `ys` count once. -/
theorem spec_append (xs ys : List UInt8) :
    spec (xs ++ ys) = join (spec xs) (spec ys) (ByteText.endsWord xs && ByteText.startsWord ys) := by
  have := ByteText.wordCount_append xs ys
  simp only [spec_eq, join, List.count_append, List.length_append, Counts.mk.injEq, true_and,
    and_true]
  omega

/-- Concatenating measured text combines the cached counts with the cached boundary bits. -/
theorem ofText_append (a b : KWBytes) :
    ofText (a ++ b) = join (ofText a) (ofText b) (a.endsWord && b.startsWord) := by
  rw [ofText_eq_spec, ofText_eq_spec, ofText_eq_spec, KWBytes.toBytes_append,
    KBytes.toList_append, spec_append, a.endsWord_eq, b.startsWord_eq]; rfl

/-- Text appended chunk by chunk reports the reference counts of the concatenated bytes. -/
theorem ofText_foldl (chunks : List KWBytes) :
    ofText (chunks.foldl (· ++ ·) KWBytes.empty) =
      spec (chunks.map fun c => c.toBytes.toList).flatten := by
  rw [ofText_eq_spec, Proofs.Prelude.Wc.toList_foldl]; rfl

/-- `wc -l` is the LF count, one less than the number of logical lines. -/
theorem newlines_add_one (t : KWBytes) : (ofText t).newlines + 1 = t.lineCount := rfl

/-- No word spans an LF, so the words of a text are the sum over its logical lines. -/
theorem words_eq_sum_lines (t : KWBytes) :
    (ofText t).words = (t.lines.map fun l => (spec l).words).sum := by
  simp only [spec_eq]
  exact (KWBytes.sum_wordCount_lines t).symm

end Silmaril.Wc
