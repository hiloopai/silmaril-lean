module

import Silmaril.Servers.Redis.ListArgv.Thms
import all Silmaril.Servers.Redis.Data.Lists.Defs

namespace Silmaril.Servers.Redis.ListArgv

private def key : Key := [0, 255]
private def item : Bytes := [0, 13, 10, 255]
private def suffix : Bytes := [0, 255, 0x2a, 0x31]
private def store : Data.Store := Data.Store.empty.write key (some (.list item [[]]))
private def argv (words : List String) : List Bytes := words.map ascii

example : signed? (ascii "0") = some 0 := by cbv
example : signed? (ascii "-9223372036854775808") = some longMin := by cbv
example : signed? (ascii "9223372036854775807") = some longMax := by cbv
example : (["", "-0", "+1", "01", "-01", " 1", "1 ", "1.0", "1e0", "١",
    "9223372036854775808", "-9223372036854775809", "999999999999999999999"].map
    (signed? ∘ ascii)).all Option.isNone = true := by cbv
example : signed? [0x31, 0, 0x32] = none := by cbv

example : decode [ascii "lPuSh", key, item, []] = .ok (.inl (.lpush key item [[]])) := by cbv
example : decode [ascii "lPOP", key] = .ok (.inl (.lpop key)) := by cbv
example : decode [ascii "lPOP", key, ascii "0"] = .ok (.inr (.lpop key 0)) := by cbv
example : decode [ascii "rPOP", key] = .ok (.inr (.rpop key none)) := by cbv
example : decode [ascii "rPOP", key, ascii "2"] = .ok (.inr (.rpop key (some 2))) := by cbv
example : decode [ascii "LINDEX", key, ascii "-9223372036854775808"] =
    .ok (.inr (.lindex key longMin)) := by cbv
example : decode (argv ["LRANGE", "", "0", "9223372036854775807"]) =
    .ok (.inr (.lrange [] 0 longMax)) := by cbv
example : decode [ascii "LSET", key, ascii "-1", item] =
    .ok (.inr (.lset key (-1) item)) := by cbv
example : decode [ascii "LREM", key, ascii "-1", item] =
    .ok (.inr (.lrem key (-1) item)) := by cbv
example : decode (argv ["LTRIM", "", "1", "-1"]) = .ok (.inr (.ltrim [] 1 (-1))) := by cbv

example : decode ([ascii "lpos", key, item] ++ argv
    ["COUNT", "1", "rAnK", "-1", "COUNT", "0", "MAXLEN", "2"]) =
    .ok (.inr (.lpos key item [.count 1, .rank (-1), .count 0, .maxLen 2])) := by cbv
example : decode (argv ["LMPOP", "2", "RIGHT", "", "lEfT", "cOuNt", "4"]) =
    .ok (.inr (.lmpop (ascii "RIGHT") [[]] .left (some 4))) := by cbv
example : decode (argv ["LMPOP", "1", "", "RIGHT"]) =
    .ok (.inr (.lmpop [] [] .right none)) := by cbv
example : decode (argv ["LMOVEM", "", "x", "RIGHT", "LEFT"]) =
    .ok (.inr (.lmovem [] (ascii "x") .right .left none)) := by cbv
example : decode (argv ["LMOVEM", "", "x", "LEFT", "RIGHT", "cOuNt", "1", "BULK"]) =
    .ok (.inr (.lmovem [] (ascii "x") .left .right (some (.upTo 1 .bulk)))) := by cbv
example : decode (argv ["LMOVEM", "x", "", "LEFT", "RIGHT", "EXACTLY", "2", "oBo"]) =
    .ok (.inr (.lmovem (ascii "x") [] .left .right (some (.exactly 2 .oneByOne)))) := by cbv

example : decode [] = .error .missingCommand := rfl
example : decode (argv ["BLPOP", "x", "1"]) = .error .unsupportedCommand := by cbv
example : decode (argv ["LSET", "x", "bad"]) = .error (.wrongArity .lset) := by cbv
example : decode (argv ["LPOP", "x", "bad", "extra"]) = .error (.wrongArity .lpop) := by cbv
example : decode (argv ["RPOP", "x", "-1"]) = .error (.outOfRange .popCount) := by cbv
example : decode (argv ["LREM", "x", "-9223372036854775808", "v"]) =
    .error (.outOfRange .removalCount) := by cbv
example : decode (argv ["LPOS", "x", "v", "rank", "0", "junk"]) = .error .zeroRank := by cbv
example : decode (argv ["LPOS", "x", "v", "rank", "-9223372036854775808", "rank", "1"]) =
    .error (.outOfRange .rank) := by cbv
example : decode (argv ["LPOS", "x", "v", "count", "00", "junk"]) =
    .error (.invalidInteger .positionCount) := by cbv
example : decode (argv ["LPOS", "x", "v", "maxlen"]) = .error .syntax := by cbv
example : decode (argv ["LMPOP", "bad", "x"]) = .error (.wrongArity .lmpop) := by cbv
example : decode (argv ["LMPOP", "0", "x", "LEFT"]) = .error (.outOfRange .numKeys) := by cbv
example : decode (argv ["LMPOP", "3", "x", "LEFT"]) = .error .syntax := by cbv
example : decode (argv ["LMPOP", "1", "x", "RIGHT", "count", "0", "junk"]) =
    .error (.outOfRange .multiCount) := by cbv
example : decode (argv ["LMPOP", "1", "x", "RIGHT", "count", "1", "count", "2"]) =
    .error .syntax := by cbv
example : decode (argv ["LMOVEM", "x", "y", "LEFT", "RIGHT", "COUNT", "bad"]) =
    .error .syntax := by cbv
example : decode (argv ["LMOVEM", "x", "y", "LEFT", "RIGHT", "COUNT", "bad", "JUNK"]) =
    .error (.invalidInteger .multiCount) := by cbv
example : decode (argv ["LMOVE", "x", "y"] ++ [ascii "LEFT" ++ [0, 255], ascii "RIGHT"]) =
    .error .syntax := by cbv

private def bulkLset : Bytes :=
  ascii "*4\r\n$4\r\nlSeT\r\n$2\r\n" ++ key ++ ascii "\r\n$2\r\n-1\r\n$4\r\n" ++ item ++
    ascii "\r\n"

example :
    driveFrame Data.Limits.default store 7 (bulkLset ++ suffix) =
      (.ok (.executed ⟨7, .inr (.lset key (-1) item), .ok .ok⟩, suffix),
        store.write key (some (.list item [item]))) := by
  cbv

example (initial : Data.Store) :
    driveFrame Data.Limits.default initial 8 (ascii "LSET missing +1 x\n" ++ suffix) =
      (.ok (.rejected (.invalidInteger .index), suffix), initial) := by cbv

example :
    driveFrame Data.Limits.default Data.Store.empty 8 (ascii "LSET missing 0 x\n" ++ suffix) =
      (.ok (.executed ⟨8, .inr (.lset (ascii "missing") 0 (ascii "x")), .error .noSuchKey⟩, suffix),
        Data.Store.empty) := by cbv

example (initial : Data.Store) :
    driveFrame Data.Limits.default initial 9 (ascii "LTRIM bad 1\n" ++ suffix) =
      (.ok (.rejected (.wrongArity .ltrim), suffix), initial) := by cbv

example (initial : Data.Store) :
    driveFrame Data.Limits.default initial 10 (ascii "RPOP x bad") =
      (.error (.incomplete, ascii "RPOP x bad"), initial) := by cbv

example (initial : Data.Store) :
    driveFrame Data.Limits.default initial 11 (ascii "RPUSH 'x\n" ++ suffix) =
      (.error (.invalid, ascii "RPUSH 'x\n" ++ suffix), initial) := by cbv

end Silmaril.Servers.Redis.ListArgv
