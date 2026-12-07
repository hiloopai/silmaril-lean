import Silmaril.Formats.Car.Thms
import Silmaril.Formats.Dasl.Car.Thms

open Silmaril.Formats.Car
open Silmaril.Formats.Cbor.Drisl

private def unitCid : CidCodec Unit where
  bytes _ := [0x01]
  parse? bytes := if bytes = [0x01] then some () else none

private def sample : File Unit where
  header := ⟨[()]⟩
  blocks := [{cid := (), bytes := [0x42, 0x43]}]

private def byteDecoder : Decoder Unit Nat where
  parse? _ bytes := if bytes = [0x42, 0x43] then some 1729 else none

example : (render? unitCid sample).isSome := by decide
example : sample.decode? byteDecoder () = some 1729 := by decide

example : readVarint 10 [0xAC, 0x02, 0xFF] = some (300, [0xFF]) := by decide
example : splitCid? unitCid [0x01, 0x42] = some ((), [0x42]) := by decide
example : (parseBlocks? unitCid [0x02, 0x01, 0x42]).isSome := by decide

example (verify : Unit → Bytes → Bool) (file : File Unit) :
    IndexVerified verify (file.checkedIndex verify) :=
  checkedIndex_verified verify file

example : Profile.drislI64FloatsExactCid.int64 = true := by decide
example : Profile.drislI64FloatsExactCid.floats = true := by decide

