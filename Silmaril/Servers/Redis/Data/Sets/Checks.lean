module

import Silmaril.Servers.Redis.Data.Sets.Thms
import Silmaril.Servers.Redis.Data.Thms

namespace Silmaril.Servers.Redis.Data.Sets

private def k : Key := [0, 255]
private def dest : Key := []
private def missing : Key := [77]
private def mixed : Store :=
  (Store.empty.write k (some (.memberSet ⟨[[], [255]], by decide, by decide⟩))).setString dest [1]

example : stepWith Store.empty (.sadd k [] [[255], []]) [] =
    some (.ok (.integer 2),
      Store.empty.write k (some (.memberSet ⟨[[255], []], by decide, by decide⟩))) := rfl

example : stepWith mixed (.smismember k [] [[1], [255], []]) [] =
    some (.ok (.array [.integer 1, .integer 0, .integer 1, .integer 1]), mixed) := rfl

example : stepWith mixed (.smove missing dest []) [] =
    some (.ok (.integer 0), mixed) := rfl

example : stepWith mixed (.smove k dest [42]) [] = some (.error .wrongType, mixed) := rfl

example : stepWith mixed (.smove k k []) [] = some (.ok (.integer 1), mixed) := rfl

example : stepWith mixed (.smove k k [42]) [] = some (.ok (.integer 0), mixed) := rfl

example : stepWith mixed (.sinter missing [dest]) [] = some (.error .wrongType, mixed) := rfl

example : stepWith mixed (.sdiff missing [dest]) [] = some (.error .wrongType, mixed) := rfl

example : atomic mixed (.sunion k [missing, k]) (.ok (.array [.bulk [255], .bulk []])) mixed :=
  ⟨[[255], []], rfl⟩

example : atomic mixed (.sunion k [missing, k]) (.ok (.array [.bulk [], .bulk [255]])) mixed :=
  ⟨[[], [255]], rfl⟩

example : stepWith mixed (.smembers k) [[], []] = none := rfl

example : stepWith mixed (.sdiffstore k k [k]) [] =
    some (.ok (.integer 0), mixed.write k none) := rfl

example : stepWith mixed (.sinterstore dest k [missing]) [] =
    some (.ok (.integer 0), mixed.write dest none) := rfl

example : stepWith mixed (.sunionstore dest k [missing]) [] =
    some (.ok (.integer 2), mixed.write dest (mixed k)) := rfl

example : stepWith mixed (.sunioncard k [k] [1, 0]) [] =
    some (.ok (.integer 2), mixed) := rfl

example : stepWith mixed (.sdiffcard k [missing] [1]) [] =
    some (.ok (.integer 1), mixed) := rfl

example : stepWith mixed (.sintercard dest [missing] [-1, 1]) [] =
    some (.error .setLimitOutOfRange, mixed) := rfl

example : stepWith mixed (.srandmember k (some (-3))) [[], [], [255]] =
    some (.ok (.array [.bulk [], .bulk [], .bulk [255]]), mixed) := rfl

example : stepWith mixed (.srandmember k (some 2)) [[], []] = none := rfl

example : stepWith mixed (.srandmember k (some 1)) [[1]] = none := rfl

example : stepWith mixed (.srandmember k (some (-9223372036854775808))) [] =
    some (.error .signedMagnitudeOutOfRange, mixed) := rfl

example : stepWith mixed (.spop dest (some (-1))) [] =
    some (.error .nonnegativeRequired, mixed) := rfl

example : stepWith mixed (.spop dest (some 0)) [] = some (.error .wrongType, mixed) := rfl

example : stepWith mixed (.spop missing none) [] = some (.ok .null, mixed) := rfl

example : stepWith mixed (.spop missing (some 1)) [] =
    some (.ok (.array []), mixed) := rfl

example : stepWith mixed (.spop k (some 30)) [[255], []] =
    some (.ok (.array [.bulk [255], .bulk []]), mixed.write k none) := rfl

example : stepWith mixed (.spop k none) [[]] =
    some (.ok (.bulk []),
      mixed.write k (some (.memberSet ⟨[[255]], by decide, by decide⟩))) := rfl

example : step Limits.default mixed (.get k) = (.error .wrongType, mixed) := rfl

example : step Limits.default mixed (.mget k [dest]) =
    (.ok (.array [.null, .bulk [1]]), mixed) := rfl

example : step Limits.default mixed (.lpush k [] []) = (.error .wrongType, mixed) := rfl

example : step Limits.default mixed (.lpop k) = (.error .wrongType, mixed) := rfl

example : step Limits.default mixed (.del k [k]) = (.ok (.integer 1), mixed.write k none) := rfl

end Silmaril.Servers.Redis.Data.Sets
