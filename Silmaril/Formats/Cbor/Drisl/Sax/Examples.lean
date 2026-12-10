module

import Silmaril.Formats.Cbor.Drisl.Sax.Thms

namespace Silmaril.Formats.Cbor.Drisl.Sax

private def drisl := translate drislCbor (Cid.codec .dasl)

-- A tag consumes a value slot but emits no event until the CID is complete.
example : feed drislCbor (Cid.codec .dasl) initial [.beginArray (some 1), .tag 42] =
    some (.link (.items 1 0 .done), [.beginArray 1]) := rfl

private def payload := [0, 1, 0x55, 0x1e, 32] ++ List.replicate 32 (0 : UInt8)

example : (translate drislCbor (Cid.codec .bdasl) [.tag 42, .bytes payload]).isSome := by decide +kernel
example : drisl [.tag 42, .bytes payload] = none := by decide +kernel
example : drisl [.tag 42] = none := rfl
example : drisl [.tag 42, .bytes [1, 0x71]] = none := rfl
example : drisl [.tag 2, .bytes [1]] = none := rfl

-- Encoded text length precedes lexicographic content. "b" precedes "aa".
private def pairs (a b : List UInt8) : List Cbor.Event :=
  [.beginMap (some 2), .text a, .simple 22, .text b, .simple 21, .endMap (some 2)]

example : (drisl (pairs [98] [97, 97])).isSome := by decide +kernel
example : drisl (pairs [97, 97] [98]) = none := by decide +kernel
example : drisl (pairs [98] [98]) = none := by decide +kernel
example : drisl [.beginMap (some 1), .bytes [], .simple 22, .endMap (some 1)] = none := rfl
example : drisl [.text [0xff]] = none := by decide +kernel
example : drisl [.beginArray (some 0), .endArray (some 1)] = none := rfl
example : drisl [.beginMap none, .endMap none] = none := rfl

example : (drisl [.nint (2^63)]).isSome := by decide +kernel
example : translate i64Cbor emptyCid [.nint (2^63)] = none := by decide +kernel
example : (drisl [.float 8 0]).isSome := by decide +kernel
example : translate i64Cbor emptyCid [.float 8 0] = none := rfl
example : drisl [.float 8 (2^63)] = none := by decide +kernel
example : drisl [.float 8 0x7ff0000000000000] = none := by decide +kernel
example : drisl [.float 4 0] = none := rfl

end Silmaril.Formats.Cbor.Drisl.Sax
