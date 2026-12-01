module

public import Silmaril.Prelude.ByteText.Defs
import Silmaril.Proofs.Prelude.ByteText.Basic

@[expose] public section

namespace Silmaril.ByteText

@[simp] theorem wordCount_nil : wordCount [] = 0 := rfl

@[simp] theorem startsWord_nil : startsWord [] = false := rfl

@[simp] theorem endsWord_nil : endsWord [] = false := rfl

/-- Appending adds word counts, except that a word ending `xs` and a word starting `ys`
join into one. -/
theorem wordCount_append (xs ys : List UInt8) :
    wordCount (xs ++ ys) + (if endsWord xs && startsWord ys then 1 else 0) =
      wordCount xs + wordCount ys :=
  Proofs.Prelude.ByteText.wordCount_append xs ys

theorem startsWord_append (xs ys : List UInt8) :
    startsWord (xs ++ ys) = if xs = [] then startsWord ys else startsWord xs :=
  Proofs.Prelude.ByteText.startsWord_append xs ys

theorem endsWord_append (xs ys : List UInt8) :
    endsWord (xs ++ ys) = if ys = [] then endsWord xs else endsWord ys :=
  Proofs.Prelude.ByteText.endsWord_append xs ys

theorem length_words (bs : List UInt8) : (words bs).length = wordCount bs :=
  Proofs.Prelude.ByteText.length_words bs

/-- `words` keeps exactly the word bytes, in order. -/
theorem flatten_words (bs : List UInt8) : (words bs).flatten = bs.filter isWordByte :=
  Proofs.Prelude.ByteText.flatten_words bs

theorem mem_words {bs w : List UInt8} (h : w ∈ words bs) :
    w ≠ [] ∧ ∀ b ∈ w, isWordByte b :=
  Proofs.Prelude.ByteText.mem_words bs w h

/-- `lines` is lossless. -/
theorem flatten_lines (bs : List UInt8) : (lines bs).flatten = bs :=
  Proofs.Prelude.ByteText.flatten_lines bs

/-- There is one logical line more than there are LFs. -/
theorem length_lines (bs : List UInt8) : (lines bs).length = bs.count 0x0A + 1 :=
  Proofs.Prelude.ByteText.length_lines bs

/-- LF is whitespace, so no word spans two lines. -/
theorem sum_wordCount_lines (bs : List UInt8) :
    ((lines bs).map wordCount).sum = wordCount bs :=
  Proofs.Prelude.ByteText.sum_wordCount_lines bs

theorem sum_length_lineWords (bs : List UInt8) :
    ((lineWords bs).map List.length).sum = wordCount bs :=
  Proofs.Prelude.ByteText.sum_length_lineWords bs

end Silmaril.ByteText
