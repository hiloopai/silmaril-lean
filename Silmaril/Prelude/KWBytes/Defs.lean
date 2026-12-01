module

public import Silmaril.Prelude.KLBytes.Thms
public import Silmaril.Prelude.ByteText.Thms
import Init.Omega

/-! # Measured binary text with words

`KWBytes` extends `KLBytes` with a cached word count and a boundary summary. Bytes, the
byte count, the LF count and the line queries are those of the underlying `KLBytes`; every
byte is preserved verbatim, including invalid UTF-8.

Whitespace is the C/POSIX-locale ASCII set (bytes 9–13 and 32), and a word is a maximal run
of other bytes, as in `wc -w`. `lineCount` is the number of logical lines, `lfCount + 1`;
`wc -l` reports `lfCount`. See `Silmaril.ByteText` for the list-level specification.

The boundary summary records whether the first and the last byte are word bytes. Appending
adds the cached word counts and subtracts one when a word at the end of the left side meets a
word at the start of the right side, so concatenation never rescans bytes. Construction and
slicing count words in the decoded bytes.
-/

@[expose] public section

namespace Silmaril

/-- Raw bytes with correct cached line and word measures. -/
structure KWBytes where
  /-- The bytes with their cached length and LF count. -/
  toText : KLBytes
  /-- The cached number of maximal non-whitespace runs. -/
  wordCount : Nat
  /-- Whether the first byte exists and is not whitespace. -/
  startsWord : Bool
  /-- Whether the last byte exists and is not whitespace. -/
  endsWord : Bool
  /-- The word cache agrees with the raw bytes. -/
  wordCount_eq : wordCount = ByteText.wordCount toText.toBytes.toList
  /-- The leading-boundary cache agrees with the raw bytes. -/
  startsWord_eq : startsWord = ByteText.startsWord toText.toBytes.toList
  /-- The trailing-boundary cache agrees with the raw bytes. -/
  endsWord_eq : endsWord = ByteText.endsWord toText.toBytes.toList

namespace KWBytes

/-- The original byte tree. -/
def toBytes (t : KWBytes) : KBytes := t.toText.toBytes

/-- The byte tree's cached length. -/
def byteCount (t : KWBytes) : Nat := t.toText.byteCount

/-- The cached number of LF bytes, which is what `wc -l` reports. -/
def lfCount (t : KWBytes) : Nat := t.toText.lfCount

/-- The number of logical lines, `lfCount + 1`. -/
def lineCount (t : KWBytes) : Nat := t.toText.lineCount

/-- Measure the words of measured text. -/
def ofText (t : KLBytes) : KWBytes :=
  ⟨t, _, _, _, rfl, rfl, rfl⟩

/-- Measure a well-formed byte tree, retaining the tree itself. -/
def ofBytes (bytes : KBytes) (h : bytes.wf = true) : KWBytes := ofText (.ofBytes bytes h)

/-- Empty text: zero bytes, zero words and one empty line. -/
def empty : KWBytes := ofText .empty

private theorem toList_eq_nil (t : KLBytes) : t.toBytes.toList = [] ↔ t.byteCount = 0 := by
  rw [KLBytes.byteCount_eq, List.length_eq_zero_iff]

/-- Concatenate in byte order, combining cached measures without rescanning. -/
def append (a b : KWBytes) : KWBytes where
  toText := a.toText ++ b.toText
  wordCount := a.wordCount + b.wordCount - (if a.endsWord && b.startsWord then 1 else 0)
  startsWord := if a.byteCount = 0 then b.startsWord else a.startsWord
  endsWord := if b.byteCount = 0 then a.endsWord else b.endsWord
  wordCount_eq := by
    have := ByteText.wordCount_append a.toText.toBytes.toList b.toText.toBytes.toList
    rw [KLBytes.toBytes_append, KBytes.toList_append, a.wordCount_eq, b.wordCount_eq,
      a.endsWord_eq, b.startsWord_eq]; omega
  startsWord_eq := by
    simp only [KLBytes.toBytes_append, KBytes.toList_append, ByteText.startsWord_append,
      toList_eq_nil, byteCount, a.startsWord_eq, b.startsWord_eq]
  endsWord_eq := by
    simp only [KLBytes.toBytes_append, KBytes.toList_append, ByteText.endsWord_append,
      toList_eq_nil, byteCount, a.endsWord_eq, b.endsWord_eq]

instance : Append KWBytes := ⟨append⟩

/-- Retain the bytes in the in-range half-open window `[off, off + width)`. -/
def slice (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount) : KWBytes :=
  ofText (t.toText.slice off width h)

/-- Replace the in-range window. A zero width inserts, and an empty replacement deletes. -/
def replace (t : KWBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KWBytes) : KWBytes :=
  t.slice 0 off (by omega) ++ replacement ++
    t.slice (off + width) (t.byteCount - (off + width)) (by omega)

/-- The line containing the given byte boundary, or `none` past EOF. -/
def lineOfOffset? (t : KWBytes) (off : Nat) : Option Nat := t.toText.lineOfOffset? off

/-- The first byte boundary of a line, or `none` if the line is out of range. -/
def lineStart? (t : KWBytes) (line : Nat) : Option Nat := t.toText.lineStart? line

/-- Lossless line view: each logical line keeps its terminating LF. -/
def lines (t : KWBytes) : List (List UInt8) := ByteText.lines t.toBytes.toList

/-- Lossy word view: the maximal non-whitespace runs, with whitespace dropped. -/
def words (t : KWBytes) : List (List UInt8) := ByteText.words t.toBytes.toList

/-- Lossy nested view: the words of each logical line. -/
def lineWords (t : KWBytes) : List (List (List UInt8)) := ByteText.lineWords t.toBytes.toList

end KWBytes
end Silmaril
