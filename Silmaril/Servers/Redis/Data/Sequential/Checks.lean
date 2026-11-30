module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.Data.Sequential.Thms

namespace Silmaril.Servers.Redis.Data.Sequential

private def key : Key := [0, 255]

example :
    let (log, final) := run Limits.default Store.empty
      [(40, ofData (.lpush key [1] [[2]])), (7, ofList (.rpush key [3] [])),
       (8, ofData (.append key [4])), (9, ofList (.rpop key (some 2))),
       (10, ofData (.lpop key)), (11, ofList (.llen key)),
       (12, ofData (.set key [9])), (13, ofList (.llen key)), (14, ofData (.get key))]
    (log.map (fun op => (op.id, op.resp)), final key) =
      ([(40, .ok (.integer 2)), (7, .ok (.integer 3)), (8, .error .wrongType),
        (9, .ok (.array [.bulk [3], .bulk [1]])), (10, .ok (.bulk [2])),
        (11, .ok (.integer 0)), (12, .ok .ok), (13, .error .wrongType), (14, .ok (.bulk [9]))],
        some (.string [9])) := rfl

private def a : Hash.Field := ([1], [11])
private def b : Hash.Field := ([2], [22])
private def hash : HashValue := ⟨[b, a], by decide, by decide⟩
private def withHash : Store := Store.empty.write key (some (.hash hash))
private def withString : Store := withHash.setString key [9]

example (reverse : Bool) : State.Legal (atomicWithHash Limits.default) Store.empty
    [⟨7, .inr (.hset key a [b]), .ok (.integer 2)⟩,
     ⟨2, .inl (ofList (.llen key)), .error .wrongType⟩,
     ⟨8, .inr (.hgetall key), .ok (Hash.Projection.pairs.reply (if reverse then [a, b] else [b, a]))⟩,
     ⟨9, .inl (ofData (.set key [9])), .ok .ok⟩,
     ⟨12, .inr (.hlen key), .error .wrongType⟩] withString := by
  refine ⟨withHash, ⟨_, rfl, rfl, rfl⟩, withHash, rfl, withHash, ?_,
    withString, rfl, withString, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨_, rfl, ?_, rfl⟩
  cases reverse
  · exact ⟨[b, a], .refl _, rfl⟩
  · exact ⟨[a, b], .swap _ _ [], rfl⟩

end Silmaril.Servers.Redis.Data.Sequential
