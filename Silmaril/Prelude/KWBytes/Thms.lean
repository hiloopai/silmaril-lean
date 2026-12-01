module

public import Silmaril.Prelude.KWBytes.Defs

@[expose] public section

namespace Silmaril.KWBytes

theorem byteCount_eq (t : KWBytes) : t.byteCount = t.toBytes.toList.length :=
  KLBytes.byteCount_eq t.toText

theorem lfCount_eq (t : KWBytes) : t.lfCount = t.toBytes.toList.count 0x0A :=
  t.toText.lfCount_eq

theorem lineCount_eq (t : KWBytes) : t.lineCount = t.lfCount + 1 := rfl

@[simp] theorem toText_ofText (t : KLBytes) : (ofText t).toText = t := rfl

@[simp] theorem toBytes_ofBytes (bytes : KBytes) (h : bytes.wf = true) :
    (ofBytes bytes h).toBytes = bytes := rfl

@[simp] theorem toBytes_empty : empty.toBytes = KBytes.empty := rfl

@[simp] theorem byteCount_empty : empty.byteCount = 0 := rfl

@[simp] theorem wordCount_empty : empty.wordCount = 0 := rfl

@[simp] theorem lineCount_empty : empty.lineCount = 1 := rfl

@[simp] theorem startsWord_empty : empty.startsWord = false := rfl

@[simp] theorem endsWord_empty : empty.endsWord = false := rfl

@[simp] theorem toText_append (a b : KWBytes) : (a ++ b).toText = a.toText ++ b.toText := rfl

@[simp] theorem toBytes_append (a b : KWBytes) :
    (a ++ b).toBytes = a.toBytes ++ b.toBytes := rfl

@[simp] theorem byteCount_append (a b : KWBytes) :
    (a ++ b).byteCount = a.byteCount + b.byteCount := rfl

@[simp] theorem lfCount_append (a b : KWBytes) :
    (a ++ b).lfCount = a.lfCount + b.lfCount := rfl

/-- Word counts add, except that a word ending `a` and a word starting `b` join into one. -/
theorem wordCount_append (a b : KWBytes) :
    (a ++ b).wordCount + (if a.endsWord && b.startsWord then 1 else 0) =
      a.wordCount + b.wordCount := by
  rw [(a ++ b).wordCount_eq, a.wordCount_eq, b.wordCount_eq, a.endsWord_eq, b.startsWord_eq]
  exact ByteText.wordCount_append _ _

@[simp] theorem byteCount_slice (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount) :
    (t.slice off width h).byteCount = width :=
  KLBytes.byteCount_slice t.toText off width h

theorem toList_slice (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount) :
    (t.slice off width h).toBytes.toList = (t.toBytes.toList.drop off).take width :=
  KLBytes.toList_slice t.toText off width h

theorem wordCount_slice (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount) :
    (t.slice off width h).wordCount =
      ByteText.wordCount ((t.toBytes.toList.drop off).take width) := by
  rw [wordCount_eq, ← toList_slice]; rfl

/-- A replacement keeps the prefix and suffix of the edited window byte for byte. -/
theorem toList_replace (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KWBytes) :
    (t.replace off width h replacement).toBytes.toList =
      t.toBytes.toList.take off ++ replacement.toBytes.toList ++
        t.toBytes.toList.drop (off + width) :=
  KLBytes.toList_replace t.toText off width h replacement.toText

theorem wordCount_replace (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KWBytes) :
    (t.replace off width h replacement).wordCount =
      ByteText.wordCount (t.toBytes.toList.take off ++ replacement.toBytes.toList ++
        t.toBytes.toList.drop (off + width)) := by
  rw [wordCount_eq, ← toList_replace]; rfl

@[simp] theorem byteCount_replace (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KWBytes) :
    (t.replace off width h replacement).byteCount = off + replacement.byteCount +
      (t.byteCount - (off + width)) :=
  KLBytes.byteCount_replace t.toText off width h replacement.toText

theorem lineOfOffset?_eq (t : KWBytes) (off : Nat) :
    t.lineOfOffset? off =
      if off ≤ t.byteCount then some ((t.toBytes.toList.take off).count 0x0A) else none :=
  KLBytes.lineOfOffset?_eq t.toText off

theorem lineStart?_isSome (t : KWBytes) (line : Nat) :
    (t.lineStart? line).isSome ↔ line < t.lineCount :=
  KLBytes.lineStart?_isSome t.toText line

/-- The line view is lossless. -/
theorem flatten_lines (t : KWBytes) : t.lines.flatten = t.toBytes.toList :=
  ByteText.flatten_lines _

theorem length_lines (t : KWBytes) : t.lines.length = t.lineCount := by
  rw [lines, ByteText.length_lines, lineCount_eq, lfCount_eq]

theorem length_words (t : KWBytes) : t.words.length = t.wordCount := by
  rw [words, ByteText.length_words, wordCount_eq]; rfl

/-- The word view keeps exactly the non-whitespace bytes. -/
theorem flatten_words (t : KWBytes) :
    t.words.flatten = t.toBytes.toList.filter ByteText.isWordByte :=
  ByteText.flatten_words _

theorem mem_words {t : KWBytes} {w : List UInt8} (h : w ∈ t.words) :
    w ≠ [] ∧ ∀ b ∈ w, ByteText.isWordByte b :=
  ByteText.mem_words h

/-- No word spans two lines, so per-line word counts add up to the cached count. -/
theorem sum_wordCount_lines (t : KWBytes) :
    (t.lines.map ByteText.wordCount).sum = t.wordCount := by
  rw [lines, ByteText.sum_wordCount_lines, wordCount_eq]; rfl

theorem sum_length_lineWords (t : KWBytes) :
    (t.lineWords.map List.length).sum = t.wordCount := by
  rw [lineWords, ByteText.sum_length_lineWords, wordCount_eq]; rfl

end Silmaril.KWBytes
