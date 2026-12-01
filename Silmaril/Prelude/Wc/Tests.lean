module

import Silmaril.Prelude.Wc.Thms

namespace Silmaril.Wc

/-- Measured text holding the given bytes. -/
private def packed (bytes : List UInt8) : KWBytes :=
  KWBytes.ofBytes (.leaf bytes.length (KBytes.leVal bytes)) rfl

/-- Cached counts and reference counts, which must agree. -/
private def both (bytes : List UInt8) : Counts × Counts := (ofText (packed bytes), spec bytes)

-- Exactly bytes 9–13 and 32 are blank.
example : (List.range 256).filter (fun n => blank n.toUInt8) = [9, 10, 11, 12, 13, 32] := by
  decide +kernel

-- Fixtures, as `(newlines, words, bytes)`. Each row also matches
-- `printf '…' | POSIXLY_CORRECT=1 LC_ALL=C wc -l -w -c` (GNU coreutils 9.7).

-- Empty input: no bytes, no words and no newlines (but one logical line).
example : both [] = (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) ∧ (packed []).lineCount = 1 := by decide +kernel

-- "a\nb": the final line has no LF, so it adds a word and a byte but no newline.
example : both [0x61, 0x0A, 0x62] = (⟨1, 2, 3⟩, ⟨1, 2, 3⟩) ∧
    (packed [0x61, 0x0A, 0x62]).lineCount = 2 := by decide +kernel

-- "a\n": a trailing LF counts once; the empty logical line after it adds nothing.
example : both [0x61, 0x0A] = (⟨1, 1, 2⟩, ⟨1, 1, 2⟩) := by decide +kernel

-- "\n\n\n": blank lines are newlines without words.
example : both [0x0A, 0x0A, 0x0A] = (⟨3, 0, 3⟩, ⟨3, 0, 3⟩) := by decide +kernel

-- "a\rb": a lone CR separates words but ends no line.
example : both [0x61, 0x0D, 0x62] = (⟨0, 2, 3⟩, ⟨0, 2, 3⟩) := by decide +kernel

-- "a b\r\nc\r\n": CRLF counts one newline per pair.
example : both [0x61, 0x20, 0x62, 0x0D, 0x0A, 0x63, 0x0D, 0x0A] = (⟨2, 3, 8⟩, ⟨2, 3, 8⟩) := by
  decide +kernel

-- "\0\0 \x80\xff \x01\n": NUL, high and control bytes are word bytes.
example : both [0x00, 0x00, 0x20, 0x80, 0xFF, 0x20, 0x01, 0x0A] = (⟨1, 3, 8⟩, ⟨1, 3, 8⟩) := by
  decide +kernel

-- "a\x85b\xa0c": NEL and NBSP are word bytes. GNU `wc -w` without `POSIXLY_CORRECT`
-- reports 2 here, splitting at 0xA0.
example : both [0x61, 0x85, 0x62, 0xA0, 0x63] = (⟨0, 1, 5⟩, ⟨0, 1, 5⟩) := by decide +kernel

-- "a\vb\fc\td": VT, FF and HT separate words.
example : both [0x61, 0x0B, 0x62, 0x0C, 0x63, 0x09, 0x64] = (⟨0, 4, 7⟩, ⟨0, 4, 7⟩) := by
  decide +kernel

-- "\x1c\x1d\x1e\x1f": the information separators are not C-locale whitespace.
example : both [0x1C, 0x1D, 0x1E, 0x1F] = (⟨0, 1, 4⟩, ⟨0, 1, 4⟩) := by decide +kernel

-- Counting across joins: a word split between chunks counts once, and a blank at either
-- side of the join keeps two words.
example : ofText (packed [0x61] ++ packed [0x62]) = ⟨0, 1, 2⟩ ∧
    ofText (packed [0x61, 0x0A] ++ packed [0x62]) = ⟨1, 2, 3⟩ ∧
    ofText (packed [0x61] ++ packed [0x0B, 0x62]) = ⟨0, 2, 3⟩ ∧
    ofText (packed [0x61] ++ KWBytes.empty ++ packed [0x62]) = ⟨0, 1, 2⟩ ∧
    ofText (packed [0x0D] ++ packed [0x0A]) = ⟨1, 0, 2⟩ := by
  decide +kernel

-- Every split point of a mixed sample, and its single-byte chunks, give the full counts.
private def sample : List UInt8 :=
  [0x20, 0xFF, 0x00, 0x09, 0x61, 0x62, 0x0D, 0x0A, 0x0A, 0x80, 0x0C, 0x63, 0x0B, 0x0A, 0x64]

example : spec sample = ⟨3, 5, 15⟩ ∧
    (List.range (sample.length + 1)).all (fun i =>
      ofText (packed (sample.take i) ++ packed (sample.drop i)) == spec sample) ∧
    ofText ((sample.map fun b => packed [b]).foldl (· ++ ·) KWBytes.empty) = spec sample := by
  decide +kernel

-- Reported fields follow the order newlines, words, bytes; no option means all three.
example : (Counts.mk 3 5 15).report {} = [3, 5, 15] ∧
    (Counts.mk 3 5 15).report { bytes := true, newlines := true } = [3, 15] ∧
    (Counts.mk 3 5 15).report { words := true } = [5] := by
  decide +kernel

end Silmaril.Wc
