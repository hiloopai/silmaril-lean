module

public import Init.Data.List.Basic

/-! # Words and lines over raw byte lists

The specification layer for measured binary text. Every function takes an arbitrary
`List UInt8`; no byte value is invalid, and nothing assumes UTF-8.

* **Whitespace** is the C/POSIX-locale `isspace` set: HT, LF, VT, FF, CR (bytes 9–13) and
  SP (32). Every other byte, including NUL, DEL and bytes ≥ 0x80, is a word byte.
* **A word** is a maximal run of word bytes, so `wordCount` agrees with `wc -w` in the C
  locale.
* **Lines** are zero-based and LF-terminated. `lines` keeps each terminating LF with the line
  it ends, so it is lossless. There is always one more logical line than there are LFs: empty
  input is one empty line, and a trailing LF gives an empty final line. `wc -l` reports the LF
  count instead.

`words` is a lossy view: it discards whitespace bytes, so different spacing gives the same
words. The word bytes themselves are kept exactly.
-/

@[expose] public section

namespace Silmaril.ByteText

/-- C/POSIX-locale ASCII whitespace: bytes 9–13 and 32. -/
def isSpace (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

/-- Any byte that is not `isSpace`. -/
def isWordByte (b : UInt8) : Bool := !isSpace b

/-- Count word starts. `inWord` says whether the byte before the list was a word byte. -/
def wordCountFrom : Bool → List UInt8 → Nat
  | _, [] => 0
  | inWord, b :: bs => (if isSpace b || inWord then 0 else 1) + wordCountFrom (isWordByte b) bs

/-- The number of maximal runs of word bytes. -/
def wordCount (bs : List UInt8) : Nat := wordCountFrom false bs

/-- The first byte exists and is a word byte. -/
def startsWord (bs : List UInt8) : Bool := bs.head?.any isWordByte

/-- The last byte exists and is a word byte. -/
def endsWord (bs : List UInt8) : Bool := bs.getLast?.any isWordByte

/-- The word bytes before the first whitespace byte, and the words after it. -/
def wordsAux : List UInt8 → List UInt8 × List (List UInt8)
  | [] => ([], [])
  | b :: bs =>
    let (w, ws) := wordsAux bs
    if isSpace b then ([], if w.isEmpty then ws else w :: ws) else (b :: w, ws)

/-- The maximal runs of word bytes, in order. Lossy: whitespace bytes are dropped. -/
def words (bs : List UInt8) : List (List UInt8) :=
  let (w, ws) := wordsAux bs
  if w.isEmpty then ws else w :: ws

/-- The bytes up to and including the first LF, and the lines after it. -/
def linesAux : List UInt8 → List UInt8 × List (List UInt8)
  | [] => ([], [])
  | b :: bs =>
    let (l, ls) := linesAux bs
    if b == 0x0A then ([b], l :: ls) else (b :: l, ls)

/-- The logical lines, each keeping its terminating LF. The last line has no LF and may be
empty. Lossless. -/
def lines (bs : List UInt8) : List (List UInt8) :=
  let (l, ls) := linesAux bs
  l :: ls

/-- The words of each logical line. Lossy in the same way as `words`. -/
def lineWords (bs : List UInt8) : List (List (List UInt8)) := (lines bs).map words

end Silmaril.ByteText
