module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Class

theorem exactClassValueIs_of_keys {heap : Heap} {left right : Value} {first second : ExactClassKey}
    (lhs : exactClassKey? heap left = some first) (rhs : exactClassKey? heap right = some second) :
    exactClassValueIs heap left right = .ok (.bool (first == second)) := by
  simp [exactClassValueIs, lhs, rhs, Pure.pure, Except.pure]

theorem exactIdentityIs_of_keys {heap : Heap} {left right : Value} {first second : ExactIdentityKey}
    (lhs : exactIdentityKey? heap left = some first) (rhs : exactIdentityKey? heap right = some second) :
    exactIdentityIs heap left right = .ok (.bool (first == second)) := by
  simp [exactIdentityIs, lhs, rhs, Pure.pure, Except.pure]

theorem exactClassValueIs_int_instance (heap : Heap) (n : Int) :
    exactClassValueIs heap (.int n) (.stockBuiltin .int) = .error .unsupportedStockClassReceiver := rfl

theorem emptyStrPayload_of_live {heap : Heap} {handle : LinkedInstance} {owner : LinkedClass}
    {dictionary : Option Core.Module.Dictionary.Object}
    (instanceLookup : heap.lookup handle.identity = some (some (.linkedInstanceData handle dictionary)))
    (ownerLookup : heap.lookup handle.classId = some (some (.linkedClass owner)))
    (sameOwner : owner.identity = handle.classId) (layout : owner.emptyStrProfile = true) :
    heap.emptyStrPayload? handle = some (Core.Text.ofString "") := by
  simp [Heap.emptyStrPayload?, instanceLookup, ownerLookup, sameOwner, layout, bind, Option.bind]

theorem initializer_emptyStr {heap : Heap} {owner : LinkedClass}
    (live : Heap.liveClass heap owner = true) (layout : owner.emptyStrProfile = true) :
    initializer heap owner = .ok none := by
  simp [initializer, live, layout]

/-- A possibly descriptor-valued slot is excluded before an ordinary
instance dictionary write, even when the instance already has that key. -/
theorem storeAttribute_suiteBlocked {heap : Heap} {instanceValue : LinkedInstance}
    {definition : LinkedClass} {dictionary : Option Core.Module.Dictionary.Object}
    {entries : List Core.Module.Dictionary.Entry} {field : String} {source : Value}
    (plainName : reserved field = false)
    (parts : instanceParts heap instanceValue = .ok (definition, dictionary, entries))
    (blocked : definition.blocksSuiteField (Core.Text.ofString field) = true) :
    storeAttribute heap (.linkedInstance instanceValue) field source = .error .unsupportedClass := by
  simp only [storeAttribute, plainName, Bool.false_eq_true, ite_false, parts, blocked, ite_true,
    bind, Except.bind]
  rfl

theorem assertEqualInstanceAlias_of_plain {heap : Heap} {handle : LinkedInstance}
    {owner : LinkedClass} {dict : Option Core.Module.Dictionary.Object}
    {entries : List Core.Module.Dictionary.Entry} {writes : Fields}
    (parts : instanceParts heap handle = .ok (owner, dict, entries)) (overlay : owner.flatWrites? = some writes)
    (stock : (flatStock owner && owner.method.isNone &&
      (owner.attributes ++ writes).all (fun field => !reserved field.1)) = true) :
    assertEqualInstanceAlias heap handle handle = .ok .none := by
  simp [assertEqualInstanceAlias, parts, overlay, bind, Except.bind, Except.mapError]
  rw [stock]
  rfl

theorem assertEqualInstanceAlias_guard {heap : Heap} {handle : LinkedInstance}
    {owner : LinkedClass} {dict : Option Core.Module.Dictionary.Object}
    {entries : List Core.Module.Dictionary.Entry} {writes : Fields}
    (parts : instanceParts heap handle = .ok (owner, dict, entries)) (overlay : owner.flatWrites? = some writes)
    (noStock : (flatStock owner && owner.method.isNone &&
      (owner.attributes ++ writes).all (fun field => !reserved field.1)) = false) :
    assertEqualInstanceAlias heap handle handle = .error .unsupportedEqualityOperands := by
  simp [assertEqualInstanceAlias, parts, overlay, bind, Except.bind, Except.mapError]
  rw [noStock]
  rfl

end Silmaril.Languages.Python.Core.Closure.Class
