module

import Silmaril.Prelude.KWBytes.Thms

namespace Silmaril.KWBytes

open ByteText

private def packed (bytes : List UInt8) : KWBytes :=
  ofBytes (.leaf bytes.length (KBytes.leVal bytes)) rfl

-- Exactly bytes 9–13 and 32 are whitespace. NUL, control bytes, DEL, NEL (0x85), NBSP (0xA0)
-- and invalid UTF-8 are word bytes.
example : (List.range 256).filter (fun n => isSpace n.toUInt8) = [9, 10, 11, 12, 13, 32] := by
  decide +kernel

example : empty.wordCount = 0 ∧ empty.words = [] ∧ empty.lines = [[]] ∧
    empty.lineWords = [[]] ∧ empty.lineCount = 1 := by
  decide +kernel

-- Arbitrary bytes form words verbatim. Mixed whitespace separates them.
private def binary : KWBytes :=
  packed [0x00, 0xFF, 0x09, 0x0B, 0x85, 0x0C, 0x0D, 0x20, 0xC3, 0x28, 0x0A, 0x7F]

example : binary.wordCount = 4 ∧
    binary.words = [[0x00, 0xFF], [0x85], [0xC3, 0x28], [0x7F]] ∧
    binary.startsWord = true ∧ binary.endsWord = true := by
  decide +kernel

-- Lines keep their LF and CR. Words never cross the LF.
example : binary.lfCount = 1 ∧ binary.lineCount = 2 ∧
    binary.lines = [[0x00, 0xFF, 0x09, 0x0B, 0x85, 0x0C, 0x0D, 0x20, 0xC3, 0x28, 0x0A], [0x7F]] ∧
    binary.lineWords = [[[0x00, 0xFF], [0x85], [0xC3, 0x28]], [[0x7F]]] := by
  decide +kernel

-- A trailing LF gives an empty final line. CRLF keeps CR in the line.
example : (packed [0x61, 0x0D, 0x0A]).lines = [[0x61, 0x0D, 0x0A], []] ∧
    (packed [0x0A, 0x0A]).lineWords = [[], [], []] := by
  decide +kernel

-- Concatenation joins adjacent words only when both sides touch at word bytes.
example : (packed [0x61] ++ packed [0x62]).wordCount = 1 ∧
    (packed [0x61, 0x20] ++ packed [0x62]).wordCount = 2 ∧
    (packed [0x61] ++ packed [0x0A, 0x62]).wordCount = 2 ∧
    (packed [0x20] ++ packed [0x20]).wordCount = 0 ∧
    (empty ++ packed [0xFF] ++ empty ++ packed [0xFE]).wordCount = 1 ∧
    (packed [0x20] ++ empty).startsWord = false ∧
    (empty ++ packed [0xFF, 0x20]).startsWord = true ∧
    (packed [0xFF, 0x20] ++ empty).endsWord = false := by
  decide +kernel

-- The cached count after any split matches a rescan of the whole byte list.
private def sample : List UInt8 :=
  [0x20, 0xFF, 0x00, 0x09, 0x61, 0x62, 0x0A, 0x0A, 0x80, 0x20, 0x0D, 0x0A, 0x63]

example : (List.range (sample.length + 1)).all (fun i =>
    (packed (sample.take i) ++ packed (sample.drop i)).wordCount == ByteText.wordCount sample &&
    (packed (sample.take i) ++ packed (sample.drop i)).startsWord == ByteText.startsWord sample &&
    (packed (sample.take i) ++ packed (sample.drop i)).endsWord == ByteText.endsWord sample) := by
  decide +kernel

-- Slicing and replacement across word boundaries.
example : ((packed sample).slice 4 2 (by decide +kernel)).words = [[0x61, 0x62]] ∧
    ((packed sample).slice 2 3 (by decide +kernel)).wordCount = 2 := by
  decide +kernel

example :
    let t := packed [0x61, 0x20, 0x62]
    -- Deleting the space joins two words; inserting a space splits one.
    (t.replace 1 1 (by decide +kernel) empty).wordCount = 1 ∧
      (t.replace 1 1 (by decide +kernel) empty).words = [[0x61, 0x62]] ∧
      ((packed [0x61, 0x62]).replace 1 0 (by decide +kernel) (packed [0x0B])).wordCount = 2 := by
  decide +kernel

end Silmaril.KWBytes
