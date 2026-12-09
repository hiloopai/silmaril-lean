module

public import Silmaril.Formats.MultipartData.Examples

namespace Silmaril.Formats.MultipartData.Tests

open Examples

-- These checks unfold the public constants from another module.
example : literalName_3_hello_5 = (.scalar (some (.number ⟨false, 5, 0⟩)) : Value) := rfl
example : literalName_3_hello_5.path = [.index 3, .key [104, 101, 108, 108, 111], .index 5] := rfl
example : literalName.get? literalName_3_hello_5.path = some literalName_3_hello_5 := by
  simp [literalName, literalName_3_hello_5.path, literalName_3_hello_5, RawSyn.get?,
    KeyedRawJson.listOf, KeyedRawJson.mapOf]
example : literalName.get? literalName_3.path = some literalName_3 := by
  simp [literalName, literalName_3.path, literalName_3, RawSyn.get?, KeyedRawJson.listOf]
example : keys.get? keys__k0061005f0062.path = some (.scalar (some (.bool true))) := by
  simp [keys, keys__k0061005f0062.path, RawSyn.get?, KeyedRawJson.mapOf]
example : keys_a_b = (.scalar (some (.bool false)) : Value) := rfl
example : keys__k = (.scalar none : Value) := rfl
example : keys__k0030 = (KeyedRawJson.listOf [] : Value) := rfl
example : keys__k0078002e0079 = (.scalar (some (.string [0xd800])) : Value) := rfl
example : keys__kd800 = (.scalar (some (.number ⟨true, 0, -2⟩)) : Value) := rfl
example : keys__kd83dde00 =
    (.scalar (some (.number ⟨true, 123456789012345678901234567890123, -4004⟩)) : Value) := rfl
example : keys_root = (KeyedRawJson.mapOf [] : Value) := rfl
example : keys__root = keys := rfl
example : keys__root.path = [] := rfl
example : Rooted.data_0 = (.scalar none : Value) := rfl
example : literalName.get? literalName_3_hello_5.path = some literalName_3_hello_5 :=
  literalName_3_hello_5.get?_path
example : keys.get? keys__root.path = some keys := keys__root.get?_path

/-- error: json_data: duplicate object keys -/
#guard_msgs in
json_data bad := r#"[0,{"a":1,"\u0061":2}]"# exposing [0]

/-- error: json_data: expected a complete RFC JSON document -/
#guard_msgs in
json_data bad := "[01]"

/-- error: json_data: expected a complete RFC JSON document -/
#guard_msgs in
json_data bad := "[0,]"

/-- error: expected a UTF-16 code unit (0–65535) -/
#guard_msgs in
json_data bad := "{}" exposing [utf16[65536]]

/-- error: json_data: no value at path [Silmaril.Formats.KeyedJsonStep.index 0] -/
#guard_msgs in
json_data bad := r#"{"0":0}"# exposing [0]

/-- error: json_data: no value at path [Silmaril.Formats.KeyedJsonStep.index 1] -/
#guard_msgs in
json_data bad := "[0]" exposing [1]

/-- error: multipart data: generated declaration name `Silmaril.Formats.MultipartData.Tests.bad_a` is repeated -/
#guard_msgs in
json_data bad := r#"{"a":0}"# exposing ["a"], [utf16[97]]

json_data bad_0 := "0"

/-- error: `Silmaril.Formats.MultipartData.Tests.bad_0` has already been declared -/
#guard_msgs in
json_data bad := "[0]" exposing [0]

private def bad_1 := false

/-- error: a private declaration `Silmaril.Formats.MultipartData.Tests.bad_1` has already been declared -/
#guard_msgs in
json_data bad := "[0,1]" exposing [1]

-- The errors above leave the root available for a subsequent valid declaration.
json_data bad := "true"

-- Internal group names are checked with the exposed names.
def big.group_0 := 0

/-- error: a private declaration `Silmaril.Formats.MultipartData.Tests.big.group_0` has already been declared -/
#guard_msgs in
json_data big := "[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]"

json_data chunks := "[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]" exposing [16]
example : chunks.get? chunks_16.path = some (.scalar (some (.number ⟨false, 16, 0⟩))) := by
  simp [chunks, chunks_16.path, RawSyn.get?, KeyedRawJson.listOf]

-- 33 numbers exceed one inline container, so the root refers to a branch over two groups.
json_data split := "[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]"
  exposing [15], [16], [32]
example : split = KeyedRawJson.listOf split.branch_1_0 := rfl
example : split.branch_1_0 = split.group_0 ++ (split.group_1 ++ split.group_2) := rfl
example : split.group_1.length = 16 ∧ split.group_2 = [.scalar (some (.number ⟨false, 32, 0⟩))] :=
  ⟨rfl, rfl⟩
example : split_16 = .scalar (some (.number ⟨false, 16, 0⟩)) := rfl
example : split.get? split_32.path = some split_32 := split_32.get?_path

end Silmaril.Formats.MultipartData.Tests
