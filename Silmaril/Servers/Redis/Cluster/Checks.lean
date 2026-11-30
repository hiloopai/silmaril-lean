module

import Silmaril.Servers.Redis.Cluster.Thms

namespace Silmaril.Servers.Redis.Cluster
private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def binaryKey : Key := [0xff, 0x7b, 0x00, 0xff, 0x7d, 0x00]

theorem crc_vectors :
    crc16 [] = 0 ∧
    crc16 (bytes "123456789") = 0x31c3 ∧
    crc16 (bytes "foo") = 0xaf96 ∧
    crc16 [0x00, 0xff] = 0x1ef0 := by decide +kernel

/-- The live CLUSTER KEYSLOT cases, including a NUL and non-UTF-8 bytes. -/
theorem slot_vectors :
    ([[], bytes "123456789", bytes "foo", bytes "{bar", bytes "foo{}{bar}",
      bytes "foo{{bar}}zap", bytes "}foo{bar}{zap}", binaryKey, [0x00, 0xff]].map keySlot) =
      [0, 12739, 12182, 4015, 8363, 4015, 5061, 7920, 7920] := by decide +kernel

theorem tag_vectors :
    hashTag? binaryKey = some [0x00, 0xff] ∧
    hashTag? (bytes "foo{}{bar}") = none ∧
    hashTag? (bytes "{bar") = none ∧
    hashTag? (bytes "foo{{bar}}zap") = some (bytes "{bar") ∧
    hashTag? (bytes "}foo{bar}{zap}") = some (bytes "bar") := by decide +kernel

-- The same full slot map as the three-primary live probe.
private def owners : Owners (Fin 3) := fun slot =>
  if slot.val ≤ 5460 then 0 else if slot.val ≤ 10922 then 1 else 2

private def initial : Stores (Fin 3) := fun _ => Store.empty
private def leftKey := bytes "{bar}left"
private def rightKey := bytes "{bar}right"
private def populated : Stores (Fin 3) :=
  let first := dispatch owners 0 initial (.set leftKey [0xff, 0x00])
  let second := dispatch owners 0 first.2 (.set rightKey [0x02])
  let third := dispatch owners 2 second.2 (.set (bytes "foo") [0x03])
  (dispatch owners 0 third.2 (.set (bytes "baz") [0x04])).2

theorem local_and_moved :
    (dispatch owners 0 populated (.get leftKey)).1 = .executed (.bulk [0xff, 0x00]) ∧
    (dispatch owners 2 populated (.lpop leftKey)).1 = .rejected (.moved 5061 0) ∧
    (dispatch owners 0 populated (.lpop leftKey)).1 = .executed (.error .wrongType) ∧
    (dispatch owners 2 populated (.set leftKey [0x01])).1 = .rejected (.moved 5061 0) ∧
    (dispatch owners 1 populated (.lpush binaryKey (bytes "tail") [bytes "head"])).1 =
      .executed (.integer 2) := by decide +kernel

theorem mixed_del :
    let crossOwner := .del leftKey [leftKey, bytes "foo"]
    let sameOwner := .del leftKey [bytes "baz"]
    (dispatch owners 2 populated crossOwner).1 = .rejected .crossSlot ∧
    (dispatch owners 0 populated sameOwner).1 = .rejected .crossSlot ∧
    (dispatch owners 0 populated sameOwner).2 0 (bytes "baz") = some (.string [0x04]) ∧
    (dispatch owners 2 populated crossOwner).2 0 leftKey = some (.string [0xff, 0x00]) ∧
    (dispatch owners 2 populated crossOwner).2 2 (bytes "foo") = some (.string [0x03]) := by
  decide +kernel

theorem duplicate_del :
    let command := .del leftKey [rightKey, leftKey, bytes "{bar}missing", rightKey]
    let result := dispatch owners 0 populated command
    (dispatch owners 2 populated command).1 = .rejected (.moved 5061 0) ∧
    result.1 = .executed (.integer 2) ∧ result.2 0 leftKey = none ∧
    result.2 0 rightKey = none ∧ result.2 2 (bytes "foo") = some (.string [0x03]) := by
  decide +kernel

end Silmaril.Servers.Redis.Cluster
