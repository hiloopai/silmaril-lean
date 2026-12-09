module

import Silmaril.Formats.Json.RawPath.Thms
import Silmaril.Formats.JsonWire.Path.Defs
import Silmaril.Formats.MultipartData.Examples

/-! Check the raw path API on the generated declarations in an importing module. -/

namespace Silmaril.Formats.MultipartData.PathChecks

open Examples
open scoped Silmaril.Formats.JsonWire.Path

attribute [local cbv_eval] RawSyn.toList_nil RawSyn.toList_cons
  RawSyn.toEntries_objNil RawSyn.toEntries_objCons

private def scopedPath : Path := JsonWire.Path.toUnits [3, "hello", 5]

private theorem scopedPath_eq : scopedPath = literalName_3_hello_5.path := by cbv

private theorem resolve_scopedPath :
    RawJsonPath.resolve literalName scopedPath = .ok (some literalName_3_hello_5) := by
  have distinct : literalName.WellFormed := by
    simp [literalName, KeyedRawJson.listOf, KeyedRawJson.mapOf, RawSyn.WellFormed,
      RawSyn.ofList, RawSyn.ofEntries]
  rw [scopedPath_eq, RawJsonPath.resolve_eq_ok_get?_of_wellFormed distinct]
  exact congrArg Except.ok literalName_3_hello_5.get?_path

private theorem reaches_scopedPath : RawJsonPath.Reaches literalName scopedPath literalName_3_hello_5 :=
  RawJsonPath.resolve_eq_ok_some_iff.mp resolve_scopedPath

example : RawJsonPath.get? literalName scopedPath = some literalName_3_hello_5 :=
  RawJsonPath.get?_eq_some_iff.mpr reaches_scopedPath

example (fallback : Value) :
    RawJsonPath.getD literalName scopedPath fallback = .ok literalName_3_hello_5 :=
  RawJsonPath.getD_eq_ok_of_reaches reaches_scopedPath fallback

-- The emitted key for this selected decimal contains an unpaired surrogate.
example : RawJsonPath.get? keys keys__kd800.path = some keys__kd800 := by cbv

example : RawJsonPath.resolve keys keys__k.path = .ok (some (.scalar none)) := by cbv

private def repeatedKey : Value := KeyedRawJson.mapOf
  [([0xd800], literalName_3_hello_5), ([0xd800], keys__k), ([0x61], keys_a_b)]

example : RawJsonPath.resolve repeatedKey [.key [0x61]] = .ok (some keys_a_b) := by cbv
example : RawJsonPath.resolve repeatedKey [.key [0x62]] = .ok none := by cbv

example : repeatedKey.get? [.key [0xd800]] = some literalName_3_hello_5 := by cbv

example : RawJsonPath.resolve repeatedKey [.key [0xd800]] = .error (.duplicateKey [0xd800]) := by
  cbv

example : RawJsonPath.getD repeatedKey [.key [0x62]] keys__k = .ok keys__k := by cbv
example : RawJsonPath.getD repeatedKey [.key [0xd800]] keys__k = .error (.duplicateKey [0xd800]) := by cbv

end Silmaril.Formats.MultipartData.PathChecks
