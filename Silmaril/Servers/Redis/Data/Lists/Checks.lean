module

import all Silmaril.Servers.Redis.Data.Lists.Defs

namespace Silmaril.Servers.Redis.Data.Lists

private def a : Key := [0, 255]
private def b : Key := []
private def missing : Key := [1]
private def base : Store :=
  (Store.empty.write a (some (.list [1] [[2], [1], [3]]))).setString b [9]

private def runList (store : Store) (command : Command) : Response × Store :=
  step Limits.default store (.inr command)

private def overflow : Int := 2 ^ 63
private def minInt : Int := -(2 ^ 63)

example : runList base (.llen missing) = (.ok (.integer 0), base) := rfl
example : runList base (.llen b) = (.error .wrongType, base) := rfl
example : runList base (.lindex missing overflow) = (.ok .null, base) := rfl
example : runList base (.lindex b overflow) = (.error .wrongType, base) := rfl
example : runList base (.lindex a (-2)) = (.ok (.bulk [1]), base) := rfl
example : runList base (.lindex a minInt) = (.ok .null, base) := rfl

example : runList base (.lrange a (-100) (-5)) = (.ok (.array []), base) := rfl
example : runList base (.lrange a (-100) (-4)) = (.ok (.array [.bulk [1]]), base) := rfl
example : runList base (.lrange b 0 overflow) = (.error .invalidInteger, base) := rfl

example : runList base (.lset missing overflow []) = (.error .noSuchKey, base) := rfl
example : runList base (.lset a (-5) []) = (.error .indexOutOfRange, base) := rfl
example : runList base (.lset a (-2) []) =
    (.ok .ok, base.write a (some (.list [1] [[2], [], [3]]))) := rfl

example : runList base (.linsert a .after [5] []) = (.ok (.integer (-1)), base) := rfl
example : runList base (.linsert a .after [1] []) =
    (.ok (.integer 5), base.write a (some (.list [1] [[], [2], [1], [3]]))) := rfl

example : runList base (.lpos a [1] [.rank (-1), .count 0]) =
    (.ok (.array [.integer 2, .integer 0]), base) := rfl
example : runList base (.lpos a [1] [.rank (-1), .count 0, .maxLen 1]) =
    (.ok (.array []), base) := rfl
example : runList base (.lpos a [1] [.rank 2, .rank (-1)]) = (.ok (.integer 2), base) := rfl
example : runList base (.lpos b [1] [.rank 0, .rank 1]) = (.error .zeroRank, base) := rfl
example : runList base (.lrem missing minInt [1]) =
    (.error .signedMagnitudeOutOfRange, base) := rfl
example : runList base (.lrem a (-1) [1]) =
    (.ok (.integer 1), base.write a (some (.list [1] [[2], [3]]))) := rfl
example : runList base (.lrem a 1 [1]) =
    (.ok (.integer 1), base.write a (some (.list [2] [[1], [3]]))) := rfl
example : runList base (.lrem a 0 [1]) =
    (.ok (.integer 2), base.write a (some (.list [2] [[3]]))) := rfl
example : runList base (.ltrim a 1 0) = (.ok .ok, base.write a none) := rfl

example : runList base (.lpushx missing [] [[1]]) = (.ok (.integer 0), base) := rfl
example : runList base (.lpushx a [] [[4]]) =
    (.ok (.integer 6), base.write a (some (.list [4] [[], [1], [2], [1], [3]]))) := rfl
example : runList base (.rpushx a [] [[4]]) =
    (.ok (.integer 6), base.write a (some (.list [1] [[2], [1], [3], [], [4]]))) := rfl

example : runList base (.lpop missing 0) = (.ok .nullArray, base) := rfl
example : runList base (.lpop a 0) = (.ok (.array []), base) := rfl
example : runList base (.lpop b 0) = (.error .wrongType, base) := rfl
example : runList base (.rpop b (some (-1))) = (.error .nonnegativeRequired, base) := rfl
example : runList base (.rpop a (some 10)) =
    (.ok (.array [.bulk [3], .bulk [1], .bulk [2], .bulk [1]]), base.write a none) := rfl

example : runList base (.lmove missing b .left .right) = (.ok .null, base) := rfl
example : runList base (.lmove a b .left .right) = (.error .wrongType, base) := rfl
example : runList base (.rpoplpush a a) =
    (.ok (.bulk [3]), base.write a (some (.list [3] [[1], [2], [1]]))) := rfl

example : runList base (.lmpop missing [b, a] .right none) = (.error .wrongType, base) := rfl
example : runList base (.lmpop missing [a, b, a] .right (some 2)) =
    (.ok (.array [.bulk a, .array [.bulk [3], .bulk [1]]]),
      base.write a (some (.list [1] [[2]]))) := rfl
example : runList base (.lmpop missing [a] .left (some 0)) =
    (.error .positiveCountRequired, base) := rfl

example : runList base (.lmovem a b .left .right (some (.exactly 5 .bulk))) =
    (.ok .nullArray, base) := rfl
example : runList base (.lmovem a a .right .right (some (.upTo 2 .oneByOne))) =
    (.ok (.array [.bulk [3], .bulk [1]]), base.write a (some (.list [1] [[2], [3], [1]]))) := rfl
example : runList base (.lmovem a a .right .right (some (.upTo 2 .bulk))) =
    (.ok (.array [.bulk [1], .bulk [3]]), base.write a (some (.list [1] [[2], [1], [3]]))) := rfl

example : atomic Limits.default base (.inr (.lset b 0 [])) (.error .wrongType) base := rfl

example :
    let (log, final) := run Limits.default Store.empty
      [(4, .inl (.lpush a [1] [[2]])), (7, .inr (.rpop a none)),
       (8, .inl (.set a [])), (9, .inr (.llen a))]
    (log.map (fun op => (op.id, op.resp)), final a) =
      ([(4, .ok (.integer 2)), (7, .ok (.bulk [1])), (8, .ok .ok), (9, .error .wrongType)],
        some (.string [])) := rfl

end Silmaril.Servers.Redis.Data.Lists
