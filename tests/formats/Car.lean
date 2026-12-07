import Silmaril.Formats.Car.Thms
import Silmaril.Formats.Dasl.Car.Thms
import Silmaril.Formats.Cbor.Drisl.Model.Thms

/-! CAR regression tests.

The DASL fixtures below were assembled independently of this library (Python `hashlib` and a
hand-written CBOR head encoder, recorded in the pull request), not rendered by `Car.render?`.
`plainCar` and `emptyCar` also parse with `@ipld/car` 5.x, which reports root
`bafkreibm6jg3ux5qumhcn2b3flc3tyu6dmlb4xa7u5bf44yegnrjhc4yeq` for `plainCar`; that reader rejects
`metaCar` because it only admits the two-entry IPLD CARv1 header schema. -/

open Silmaril.Formats.Car
open Silmaril.Formats.Cbor
open Silmaril.Formats.Cbor.Drisl

private def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex (text : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | high :: low :: rest => UInt8.ofNat (16 * hexDigit high + hexDigit low) :: go rest
    | _ => []
  go text.toList

/-! ## Varints: shortest, at most nine bytes (multiformats unsigned-varint) -/

example : readVarint 9 [0xAC, 0x02, 0xFF] = some (300, [0xFF]) := by decide
example : readVarint 9 [0x80, 0x00] = none := by decide
example : readLength? [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F] = some (2 ^ 63 - 1, []) := by
  decide
example : readLength? [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01] = none := by decide
#guard framed? (List.replicate 300 0) = some ([0xAC, 0x02] ++ List.replicate 300 0)

/-! ## Generic layer with a one-byte CID -/

private def unitCid : CidCodec Unit where
  bytes _ := [0x01]
  parse? bytes := if bytes = [0x01] then some () else none

private def unitFormat : Format Unit := Format.ofCodec unitCid

private def sample : File Unit where
  header := {roots := [()]}
  blocks := [{cid := (), bytes := [0x42, 0x43]}]

private def byteDecoder : Decoder Unit Nat where
  parse? _ bytes := if bytes = [0x42, 0x43] then some 1729 else none

-- roots are tag 42 around `00 01`; the section CID is the bare `01`
#guard render? unitFormat sample = some (hex <|
  "16" ++ "a2" ++ "65726f6f7473" ++ "81" ++ "d82a" ++ "42" ++ "0001" ++ "6776657273696f6e" ++ "01" ++
  "03" ++ "01" ++ "4243")
#guard (render? unitFormat sample >>= parse? unitFormat).map (·.blocks.length) = some 1
example : sample.decode? byteDecoder () = some 1729 := by decide
example : splitShortestCid? unitCid [0x01, 0x42] = some ((), [0x42]) := by decide
example : (parseBlocks? unitFormat [0x02, 0x01, 0x42]).isSome := by decide

-- extra entries are kept and re-emitted in key order; duplicates of `roots` are refused
private def withNote : Header Unit :=
  {roots := [], extra := [(.text "note".toUTF8.data.toList, .uint 7)]}
#guard (withNote.render? unitFormat >>= Header.parse? unitFormat).map (·.extra.length) = some 1
#guard ({roots := [], extra := [(.text rootsKey, .array [])]} : Header Unit).render? unitFormat = none

example (verify : Unit → Bytes → Bool) (file : File Unit) :
    IndexVerified verify (file.checkedIndex verify) :=
  checkedIndex_verified verify file

/-! ## DASL CAR, independently assembled bytes -/

namespace DaslFixtures

open Silmaril.Formats.Dasl.Car

private def plainCar : List UInt8 := hex <|
  "3aa265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7" ++
  "425e73043362938b98246776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b982468656c6c6f"

private def metaCar : List UInt8 := hex <|
  "9e01a4646d61736ca163737263d82a58250001711220eb989b4a620fd259ae02181bdab4fc3eb6dc" ++
  "6b45eb7322999bb1416bce318926646e6f746562686965726f6f747382d82a582500015512202cf2" ++
  "4dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824d82a58250001711220eb" ++
  "989b4a620fd259ae02181bdab4fc3eb6dc6b45eb7322999bb1416bce3189266776657273696f6e01" ++
  "29015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b982468656c" ++
  "6c6f2801711220eb989b4a620fd259ae02181bdab4fc3eb6dc6b45eb7322999bb1416bce318926a1" ++
  "616101"

private def emptyCar : List UInt8 := hex <|
  "11a265726f6f7473806776657273696f6e01"

private def untaggedCar : List UInt8 := hex <|
  "37a265726f6f7473815824015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73" ++
  "043362938b98246776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e" ++
  "5c1fa7425e73043362938b982468656c6c6f"

private def untaggedZeroCar : List UInt8 := hex <|
  "38a265726f6f747381582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e" ++
  "73043362938b98246776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b16" ++
  "1e5c1fa7425e73043362938b982468656c6c6f"

private def tagNoZeroCar : List UInt8 := hex <|
  "39a265726f6f747381d82a5824015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa742" ++
  "5e73043362938b98246776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b" ++
  "161e5c1fa7425e73043362938b982468656c6c6f"

private def unsortedCar : List UInt8 := hex <|
  "3aa26776657273696f6e0165726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5" ++
  "b9e29e1b161e5c1fa7425e73043362938b982429015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b982468656c6c6f"

private def overlongVersionCar : List UInt8 := hex <|
  "3ba265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7" ++
  "425e73043362938b98246776657273696f6e180129015512202cf24dba5fb0a30e26e83b2ac5b9e2" ++
  "9e1b161e5c1fa7425e73043362938b982468656c6c6f"

private def version2Car : List UInt8 := hex <|
  "3aa265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7" ++
  "425e73043362938b98246776657273696f6e0229015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b982468656c6c6f"

private def noRootsCar : List UInt8 := hex <|
  "0aa16776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e" ++
  "73043362938b982468656c6c6f"

private def tamperedCar : List UInt8 := hex <|
  "3aa265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7" ++
  "425e73043362938b98246776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b982468656c6c70"

private def missingRootCar : List UInt8 := hex <|
  "3aa265726f6f747381d82a58250001711220eb989b4a620fd259ae02181bdab4fc3eb6dc6b45eb73" ++
  "22999bb1416bce3189266776657273696f6e0129015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b982468656c6c6f"

private def overlongLengthCar : List UInt8 := hex <|
  "ba00a265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1f" ++
  "a7425e73043362938b98246776657273696f6e01"

private def nineByteOverlongCar : List UInt8 :=
  [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00] ++ plainCar.drop 1

private def shortSectionCar : List UInt8 := hex <|
  "3aa265726f6f747381d82a582500015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7" ++
  "425e73043362938b98246776657273696f6e0123015512202cf24dba5fb0a30e26e83b2ac5b9e29e" ++
  "1b161e5c1fa7425e73043362938b98"

private def cid1 : Option Silmaril.Formats.Dasl.Car.Cid :=
  codec.parse? (hex "015512202cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824")
private def textRoots (file : File) : List String := file.header.roots.map codec.render

-- positive: one tag-42 root, its block, matching the independent reader
#guard (parse? plainCar).map textRoots =
  some ["bafkreibm6jg3ux5qumhcn2b3flc3tyu6dmlb4xa7u5bf44yegnrjhc4yeq"]
#guard (parse? plainCar).map (·.blocks.map (·.bytes)) = some ["hello".toUTF8.data.toList]
#guard (parse? plainCar >>= render?) = some plainCar
#guard (parseVerified? plainCar).isSome
#guard (parse? emptyCar).map (·.header.roots.length) = some 0
#guard (parse? emptyCar >>= render?) = some emptyCar

-- positive: two roots and metadata entries (one holding a link) survive parse and render
#guard (parse? metaCar).map (·.header.roots.length) = some 2
#guard (parse? metaCar).map (fun file => (metadata file).length) = some 4
#guard (parse? metaCar).map (·.header.extra.length) = some 2
#guard (parse? metaCar >>= render?) = some metaCar
#guard (parseVerified? metaCar).isSome

-- negative: a root that is a plain byte string, with or without 00, or tag 42 without 00
#guard (parse? untaggedCar).isNone
#guard (parse? untaggedZeroCar).isNone
#guard (parse? tagNoZeroCar).isNone
-- negative: noncanonical DRISL (key order, overlong head) and wrong shape
#guard (parse? unsortedCar).isNone
#guard (parse? overlongVersionCar).isNone
#guard (parse? version2Car).isNone
#guard (parse? noRootsCar).isNone
-- negative: overlong length prefix, section shorter than a DASL CID
#guard (parse? overlongLengthCar).isNone
#guard (parse? nineByteOverlongCar).isNone
#guard (parse? shortSectionCar).isNone
#guard (Silmaril.Formats.Dasl.Car.parse? plainCar.dropLast).isNone
#guard (Silmaril.Formats.Dasl.Car.parse? (plainCar ++ ([0x00] : List UInt8))).isNone

-- tamper: parsing succeeds, the unverified index serves the bytes, lookup-time filtering and
-- whole-file verification refuse them
#guard (parse? tamperedCar).isSome
#guard (do let file ← parse? tamperedCar; let cid ← cid1; file.index cid).isSome
#guard (do let file ← parse? tamperedCar; let cid ← cid1; checkedIndex file cid).isNone
#guard (do let file ← parse? plainCar; let cid ← cid1; checkedIndex file cid).isSome
#guard (parse? tamperedCar).map blocksVerified = some false
#guard (parseVerified? tamperedCar).isNone

-- root presence is a separate validator: the root names a block that is absent
#guard (parse? missingRootCar).map (fun file => (blocksVerified file, rootsPresent file)) =
  some (true, false)
#guard (parseVerified? missingRootCar).isNone

end DaslFixtures

/-! ## Integer and float wire boundaries: DRISL, the i64 + f64 compromise, ATProto core -/

namespace NumberBoundaries

open Silmaril.Formats (RawJson)

private def verdicts (bytes : List UInt8) : Bool × Bool × Bool :=
  (check .drislExactCid bytes, check .drislI64FloatsExactCid bytes, check .atprotoCoreExactCid bytes)

-- 2^63 - 1, 2^63, -2^63, -2^63 - 1, 2^64 - 1, -2^64
#guard verdicts (hex "1b7fffffffffffffff") = (true, true, true)
#guard verdicts (hex "1b8000000000000000") = (true, false, false)
#guard verdicts (hex "3b7fffffffffffffff") = (true, true, true)
#guard verdicts (hex "3b8000000000000000") = (true, false, false)
#guard verdicts (hex "1bffffffffffffffff") = (true, false, false)
#guard verdicts (hex "3bffffffffffffffff") = (true, false, false)
-- 1.5 and the smallest subnormal as binary64; 1.5 as binary32; NaN; -0.0; +inf
#guard verdicts (hex "fb3ff8000000000000") = (true, true, false)
#guard verdicts (hex "fb0000000000000001") = (true, true, false)
#guard verdicts (hex "fa3fc00000") = (false, false, false)
#guard verdicts (hex "fb7ff8000000000000") = (false, false, false)
#guard verdicts (hex "fb8000000000000000") = (false, false, false)
#guard verdicts (hex "fb7ff0000000000000") = (false, false, false)
-- the codec languages agree with the profile checks
#guard (parseCbor? drislI64FloatsCbor (Cid.codec .dasl) (hex "1b8000000000000000")).isNone
#guard (parseCbor? drislCbor (Cid.codec .dasl) (hex "1b8000000000000000")).isSome
#guard (parseCbor? i64Cbor (Cid.codec .dasl) (hex "fb3ff8000000000000")).isNone

-- the compromise renderer refuses an out-of-range `Number`, which plain DRISL renders
private def integer (value : Integer) : RawJson (Scalar Number (Cid .dasl)) :=
  .scalar (.data (.number (.integer value)))
#guard renderCbor? drislI64FloatsCbor (Cid.codec .dasl) (integer (.uint (2 ^ 63 - 1))) =
  some (hex "1b7fffffffffffffff")
#guard renderCbor? drislI64FloatsCbor (Cid.codec .dasl) (integer (.uint (2 ^ 63))) = none
#guard renderCbor? drislI64FloatsCbor (Cid.codec .dasl) (integer (.nint (2 ^ 63 - 1))) =
  some (hex "3b7fffffffffffffff")
#guard renderCbor? drislI64FloatsCbor (Cid.codec .dasl) (integer (.nint (2 ^ 63))) = none
#guard renderCbor? drislCbor (Cid.codec .dasl) (integer (.uint (2 ^ 63))) = some (hex "1b8000000000000000")
-- ATProto core takes `Int64`, so out-of-range integers are not even expressible
#guard renderCbor? i64Cbor (Cid.codec .dasl) (.scalar (.data (.number (-2 ^ 63 : Int64)))) =
  some (hex "3b7fffffffffffffff")

example {tree : RawJson (Scalar Number (Cid .dasl))} {bytes : List UInt8}
    (rendered : renderCbor? drislI64FloatsCbor (Cid.codec .dasl) tree = some bytes) :
    check .drislI64FloatsExactCid bytes = true :=
  drislI64Floats_render_check rendered

example : Profile.drislI64FloatsExactCid.int64 = true := by decide
example : Profile.drislI64FloatsExactCid.floats = true := by decide

end NumberBoundaries
