module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs

namespace Silmaril.Servers.Redis.Data.Hash

private def key : Key := [0, 255]
private def a : Bytes := []
private def b : Bytes := [98]
private def missing : Bytes := [109]
private def empty : Store := Store.empty
private def strings : Store := empty.setString key []
private def lists : Store := empty.write key (some (.list [] []))

private def next (store : Store) (command : Command) : Store :=
  match execute store command with
  | .ok (_, updated) => updated
  | .error _ => store

private def hash : Store := next empty (.hset key (a, [255]) [(b, []), (a, [13, 10])])

example : (execute empty (.hset key (a, [255]) [(b, []), (a, [13, 10])])).map Prod.fst =
    .ok (.exact (.integer 2)) := rfl

example : atomic hash (.hmget key b [missing, a, b])
    (.ok (.array [.bulk [], .null, .bulk [13, 10], .bulk []])) hash :=
  ⟨_, rfl, rfl, rfl⟩

example : atomic empty (.hmget key a [a, b]) (.ok (.array [.null, .null, .null])) empty :=
  ⟨_, rfl, rfl, rfl⟩

example : atomic hash (.hsetnx key b [42]) (.ok (.integer 0)) hash :=
  ⟨_, rfl, rfl, rfl⟩

example : atomic hash (.hdel key a [a, b, b, missing]) (.ok (.integer 2)) empty := by
  refine ⟨_, rfl, rfl, ?_⟩
  change empty = hash.write key none
  funext k
  change none = ((empty.write key _).write key none) k
  by_cases same : k = key <;> simp [Store.write, Store.empty, empty, same]

example : atomic lists (.hmset key (a, []) [(b, [])]) (.error .wrongType) lists :=
  ⟨rfl, rfl⟩

example : atomic strings (.hincrby key a [43, 49]) (.error .invalidInteger) strings :=
  ⟨rfl, rfl⟩

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def maximum : Store := next empty (.hset key (a, bytes "9223372036854775807") [])

example : (execute empty (.hincrby key a (bytes "9223372036854775807"))).map Prod.fst =
    .ok (.exact (.integer 9223372036854775807)) := rfl

example : atomic maximum (.hincrby key a (bytes "1")) (.error .incrementOverflow) maximum :=
  ⟨rfl, rfl⟩

example : atomic hash (.hincrby key b (bytes "1")) (.error .hashValueNotInteger) hash :=
  ⟨rfl, rfl⟩

example : atomic hash (.hgetall key) (.ok (.array [.bulk a, .bulk [13, 10], .bulk b, .bulk []]))
    hash :=
  ⟨_, rfl, ⟨[(a, [13, 10]), (b, [])], .refl _, rfl⟩, rfl⟩

example : atomic hash (.hgetall key) (.ok (.array [.bulk b, .bulk [], .bulk a, .bulk [13, 10]]))
    hash :=
  ⟨_, rfl, ⟨[(b, []), (a, [13, 10])], .swap _ _ [], rfl⟩, rfl⟩

example : atomic hash (.hrandfieldCount key (bytes "-2") true)
    (.ok (.array [.bulk b, .bulk [], .bulk b, .bulk []])) hash := by
  refine ⟨_, rfl, ⟨[(b, []), (b, [])], rfl, ?_, by decide, rfl⟩, rfl⟩
  change ∀ entry ∈ [(b, []), (b, [])], entry ∈ [(a, [13, 10]), (b, [])]
  simp

example : ¬ atomic hash (.hrandfieldCount key (bytes "2") false)
    (.ok (.array [.bulk b, .bulk b])) hash := by
  intro h
  obtain ⟨_, eq, allowed, _⟩ := h
  cases eq
  change (ReplySpec.sample [(a, [13, 10]), (b, [])] 2 false .fields).Allows _ at allowed
  obtain ⟨draws, _, _, distinct, reply⟩ := allowed
  change Reply.array [.bulk b, .bulk b] =
    Reply.array (draws.flatMap fun entry => [.bulk entry.1]) at reply
  have h := Data.Reply.array.inj reply.symm
  rw [← List.map_eq_flatMap] at h
  have names : draws.map Prod.fst = [b, b] := by
    simpa [Function.comp_def] using
      congrArg (List.map (fun r : Reply => match r with | .bulk name => name | _ => [])) h
  simpa [names] using distinct rfl

example : Data.step Limits.default hash (.get key) = (.error .wrongType, hash) := rfl
example : (Data.step Limits.default hash (.mget key [key])).1 = .ok (.array [.null, .null]) := rfl
example : Data.step Limits.default hash (.lpop key) = (.error .wrongType, hash) := rfl
example : Data.step Limits.default hash (.lpush key [] []) = (.error .wrongType, hash) := rfl
example : (Data.step Limits.default hash (.del key [])).2 key = none := rfl
example : (Data.step Limits.default hash (.set key [255])).2 key = some (.string [255]) := rfl

private def listKey : Key := [1]
private def stringKey : Key := [2]
private def mixed : Store :=
  (Data.step Limits.default (hash.setString stringKey [3]) (.lpush listKey [1] [[2]])).2

private def listStep (store : Store) (command : Lists.Command) : Response × Store :=
  Lists.step Limits.default store (.inr command)

example : atomic mixed (.hdel listKey a [b]) (.error .wrongType) mixed := ⟨rfl, rfl⟩

example : listStep mixed (.lmove listKey key .left .right) = (.error .wrongType, mixed) := rfl

example : listStep mixed (.lmove key listKey .left .right) = (.error .wrongType, mixed) := rfl

example : listStep mixed (.rpop key (some (-1))) = (.error .nonnegativeRequired, mixed) := rfl

example : listStep mixed (.rpop missing (some 1)) = (.ok .nullArray, mixed) := rfl

example : listStep mixed (.lmpop missing [key, listKey] .left none) =
    (.error .wrongType, mixed) := rfl

example : listStep mixed (.lmpop missing [listKey, key] .left none) =
    (.ok (.array [.bulk listKey, .array [.bulk [2]]]), mixed.write listKey (some (.list [1] []))) :=
  rfl

example : (Data.step Limits.default mixed (.mget key [listKey, stringKey])).1 =
    .ok (.array [.null, .null, .bulk [3]]) := rfl

example : Data.step Limits.default mixed (.del key [listKey, key, missing]) =
    (.ok (.integer 2), (mixed.write key none).write listKey none) := rfl

example : Data.step Limits.default mixed (.mset key [5] [(listKey, [])]) =
    (.ok .ok, (mixed.setString key [5]).setString listKey []) := rfl

end Silmaril.Servers.Redis.Data.Hash
