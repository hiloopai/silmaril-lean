module

import Silmaril.Formats.Dasl.Json.Index.Thms

namespace Silmaril.Formats.Dasl.Json.Index

private def left : Sequence Value 2 := Sequence.ofArray #[.string "first", .bool true]
private def right : Sequence Value 2 := Sequence.ofArray #[.null, .i64 17]

example : step? (left.append right).value (.index 2) = some .null := rfl
example : step? (left.append right).value (.index 4) = none := rfl

private def fields : Sequence (String × Value) 2 := Sequence.ofArray #[("z", .null), ("a", .i64 17)]
private def a := Map.single "a" (1 : Fin 2)
private def z := Map.single "z" (0 : Fin 2)

private theorem az : "a" < "z" := of_decide_eq_true (inst := keyLT "a" "z") rfl

private def indexed : Object fields where
  positions := a.join z "z"
  valid := Map.join_valid (Map.single_valid _ _) (Map.single_valid _ _)
    (Map.single_between _ _) (Map.single_between _ _) az
  cardinality := by
    unfold a z
    rw [Map.join_card (Map.single_between "a" (1 : Fin 2)) (Map.single_between "z" (0 : Fin 2)) az]
    simp [Map.single]
  agrees := Map.join_all "z" (Map.single_all (by rfl)) (Map.single_all (by rfl))

example : step? indexed.value (.key "z") = some .null := by
  rw [Object.value_key]
  rfl

example : step? indexed.value (.key "missing") = none := by
  rw [Object.value_key]
  rfl

example : indexed.positions.find? "z" = some (0 : Fin 2) := indexed.covers 0
example : indexed.positions.find? "a" = some (1 : Fin 2) := indexed.covers 1

end Silmaril.Formats.Dasl.Json.Index
