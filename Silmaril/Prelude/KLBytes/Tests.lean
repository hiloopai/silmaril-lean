module

import Silmaril.Prelude.KLBytes.Thms

namespace Silmaril.KLBytes

private def packed (bytes : List UInt8) : KLBytes :=
  ofBytes (.leaf bytes.length (KBytes.leVal bytes)) rfl

private def binaryText : KLBytes :=
  packed [0xFF, 0x0D] ++ packed [0x0A, 0x0A]

example : empty.lineCount = 1 ∧ empty.lineOfOffset? 0 = some 0 ∧
    empty.lineOfOffset? 1 = none ∧ empty.lineStart? 0 = some 0 ∧ empty.lineStart? 1 = none := by
  decide +kernel

-- CR alone leaves EOF on line 0.
example : (packed [0x0D]).lineOfOffset? 1 = some 0 ∧
    (packed [0x0D]).lineStart? 1 = none := by
  decide +kernel

example : binaryText.toBytes.toList = [0xFF, 0x0D, 0x0A, 0x0A] ∧
    binaryText.byteCount = 4 ∧ binaryText.lfCount = 2 ∧ binaryText.lineCount = 3 := by
  decide +kernel

-- The join is just before the first LF. The consecutive LFs give two empty lines.
example : [0, 1, 2, 3, 4, 5].map binaryText.lineOfOffset? =
    [some 0, some 0, some 0, some 1, some 2, none] := by
  decide +kernel

example : [0, 1, 2, 3].map binaryText.lineStart? = [some 0, some 3, some 4, none] := by
  decide +kernel

example : (binaryText.slice 1 2 (by decide +kernel)).toBytes.toList = [0x0D, 0x0A] ∧
    (binaryText.slice 4 0 (by decide +kernel)).byteCount = 0 := by
  decide +kernel

example :
    let edited := binaryText.replace 1 2 (by decide +kernel) (packed [0x00])
    edited.toBytes.toList = [0xFF, 0x00, 0x0A] ∧ edited.byteCount = 3 ∧
      edited.lfCount = 1 ∧ edited.lineStart? 1 = some 3 := by
  decide +kernel

example :
    (binaryText.replace 4 0 (by decide +kernel) (packed [0xFF])).toBytes.toList =
      [0xFF, 0x0D, 0x0A, 0x0A, 0xFF] ∧
    (binaryText.replace 1 3 (by decide +kernel) empty).toBytes.toList = [0xFF] := by
  decide +kernel

end Silmaril.KLBytes
