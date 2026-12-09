module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor.Defs

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor

open Core.Closure (Value Heap LinkedClass LinkedInstance Function Failure)
open DecoratedDefinition (Reached Stop)

/-- A published setter is not a non-data slot, even if it has no getter.
`select` must classify before it can prefer an instance field. -/
theorem classify_setter {heap : Heap} {descriptor receiver : LinkedInstance}
    {owner definition : LinkedClass} {setter : Function}
    {dictionary : Option Core.Module.Dictionary.Object} {entries : List Core.Module.Dictionary.Entry}
    (parts : Core.Closure.Class.instanceParts heap descriptor = .ok (definition, dictionary, entries))
    (method : definition.method = some ("__set__", setter)) :
    classify heap receiver owner (.instanceRef descriptor) = .error .unsupportedClass := by
  simp only [classify, parts, bind, Except.bind]
  split <;> simp_all [Core.Closure.Class.reserved] <;> rfl

/-- A live suite member always goes through descriptor selection, including
when there is an own shadow. A failed selection cannot take the plain path. -/
theorem comparisonSelection_suite {heap : Heap} {receiver : LinkedInstance} {owner : LinkedClass}
    {field : String} {member : Core.Closure.SuiteField}
    {dictionary : Option Core.Module.Dictionary.Object} {entries : List Core.Module.Dictionary.Entry}
    (parts : Core.Closure.Class.instanceParts heap receiver = .ok (owner, dictionary, entries))
    (slot : owner.suiteNamespace.bind (·.lookup field) = some member) :
    comparisonSelection heap (.linkedInstance receiver) field = select heap (.linkedInstance receiver) field := by
  simp only [comparisonSelection, bind, Except.bind, parts, slot]

/-- No class-namespace selection on an owner outside the flat stock profile. -/
theorem selectClassGetter_notFlat {heap : Heap} {saved live : LinkedClass} {member : String}
    (found : heap.liveClassDefinition saved = some live)
    (notFlat : Core.Closure.Class.flatStock live = false) :
    selectClassGetter heap saved member = .error .unsupportedClass := by
  simp [selectClassGetter, found, notFlat, bind, Except.bind]
  rfl

/-- A custom metaclass rules out this class-namespace shortcut, even when
there is an own class slot with the requested name. -/
theorem selectClassGetter_customMetaclass {heap : Heap} {saved live : LinkedClass} {member : String}
    (found : heap.liveClassDefinition saved = some live) (custom : live.metaclass.isSome = true) :
    selectClassGetter heap saved member = .error .unsupportedClass := by
  apply selectClassGetter_notFlat found
  cases declared : live.metaclass <;> simp_all [Core.Closure.Class.flatStock]

/-- A class-access selection saves the live owner and the actual suite member,
not an instance receiver or the old class snapshot. -/
theorem selectClassGetter_live {heap : Heap} {saved live descriptorClass : LinkedClass}
    {descriptor : LinkedInstance} {getter : Function} {member : String}
    {dictionary : Option Core.Module.Dictionary.Object} {entries : List Core.Module.Dictionary.Entry}
    (found : heap.liveClassDefinition saved = some live)
    (ownerGuard : (Core.Closure.Class.flatStock live && live.method.isNone &&
      Core.Closure.Class.ownedScalarName member) = true)
    (slot : live.suiteNamespace.bind (·.lookup member) = some (.instanceRef descriptor))
    (parts : Core.Closure.Class.instanceParts heap descriptor = .ok (descriptorClass, dictionary, entries))
    (getterGuard : (Core.Closure.Class.flatStock descriptorClass && descriptorClass.suiteNamespace.isNone &&
      descriptorClass.attributes.all (fun (name, _) => !Core.Closure.Class.reserved name)) = true)
    (method : descriptorClass.method = some ("__get__", getter)) :
    selectClassGetter heap saved member = .ok (.classCall getter descriptor live) := by
  simp [selectClassGetter, found, ownerGuard, slot, parts, getterGuard, method, bind, Except.bind]
  rfl

/-- The selected setter and both actual instances are independent of the
contents of the receiver dictionary, including any own entry at `member`. -/
theorem selectSetter_own {heap : Heap} {receiver descriptor : LinkedInstance}
    {owner definition : LinkedClass} {setter : Function} {member : String}
    {receiverDict descriptorDict : Option Core.Module.Dictionary.Object}
    {receiverEntries descriptorEntries : List Core.Module.Dictionary.Entry}
    (receiverParts : Core.Closure.Class.instanceParts heap receiver = .ok (owner, receiverDict, receiverEntries))
    (descriptorParts : Core.Closure.Class.instanceParts heap descriptor =
      .ok (definition, descriptorDict, descriptorEntries))
    (ownerGuard : (Core.Closure.Class.flatStock owner && owner.method.isNone) = true)
    (slot : owner.suiteNamespace.bind (·.lookup member) = some (.instanceRef descriptor))
    (descriptorGuard : (Core.Closure.Class.flatStock definition && definition.suiteNamespace.isNone &&
      definition.attributes.all (fun (name, _) => !Core.Closure.Class.reserved name)) = true)
    (method : definition.method = some ("__set__", setter)) :
    selectSetter heap (.linkedInstance receiver) member = .ok (setter, descriptor, receiver) := by
  simp only [selectSetter, bind, Except.bind, receiverParts, ownerGuard, ↓reduceIte, slot,
    descriptorParts, descriptorGuard, method]
  rfl

/-- An unclassified owner cannot take the ordinary branch, even if the
receiver already has an own field at the target name. -/
theorem plainModuleStore_guard {heap : Heap} {actual : LinkedInstance} {owner : LinkedClass}
    {field : String} {saved : Value} {dictionary : Option Core.Module.Dictionary.Object}
    {entries : List Core.Module.Dictionary.Entry}
    (ordinary : Core.Closure.Class.ownedScalarName field = true)
    (parts : Core.Closure.Class.instanceParts heap actual = .ok (owner, dictionary, entries))
    (native : owner.emptyStrProfile = false)
    (guard : (Core.Closure.Class.flatStock owner && owner.method.isNone && owner.flatWrites?.isSome &&
      (Core.Closure.Class.scalarFields owner).all (fun (name, _) => !Core.Closure.Class.reserved name)) = false) :
    plainModuleStore heap (.linkedInstance actual) field saved = .error .unsupportedClass := by
  simp [plainModuleStore, ordinary, parts, native, guard, bind, Except.bind]
  rfl

theorem discardSetterReturn_ok (initial reached : Reached) (value : Value) :
    discardSetterReturn (fun _ => .ok value reached) initial = .ok () reached := rfl

theorem discardSetterReturn_error (initial reached : Reached) (failure : Stop) :
    discardSetterReturn (fun _ => .error failure reached) initial = .error failure reached := rfl

theorem preferOwn_some (entry : Core.Module.TupleDispatch.Element) (selected : Selection) :
    preferOwn (some entry) selected = .value (Value.ofTupleElement entry) := rfl

theorem storeAfterRhs_fault (target : EStateM Stop Reached Value)
    (store : Value → Value → EStateM Stop Reached Unit) (fault : Stop) (initial reached : Reached) :
    storeAfterRhs (fun _ => .error fault reached) target store initial = .error fault reached := rfl

theorem storeAfterRhs_saved (store : Value → Value → EStateM Stop Reached Unit)
    (saved receiver : Value) (initial afterRhs afterTarget : Reached) :
    storeAfterRhs (fun _ => .ok saved afterRhs) (fun _ => .ok receiver afterTarget) store initial =
      store receiver saved afterTarget := rfl

/-- Only the live class cell is replaced; global aliases keep their class
identity and no new cell is allocated. -/
theorem storeFlatField_int {heap : Heap} {handle live : LinkedClass} {field : String} {n : Int}
    (ordinary : Core.Closure.Class.ownedScalarName field = true)
    (found : heap.liveClassDefinition handle = some live)
    {writes : Core.Closure.Class.Fields}
    (profile : (Core.Closure.Class.flatStock live && live.method.isNone) = true)
    (overlay : live.flatWrites? = some writes)
    (bounded : (Core.Closure.Class.bindField (Core.Closure.Class.scalarFields live) field (.scalar (.int n))).length ≤ 32) :
    Core.Closure.Class.storeFlatField heap (.linkedClass handle) field (.int n) =
      .ok ⟨live.identity, .linkedClass { live with
        suiteNamespace := some ((Core.Closure.Class.bindField writes field (.scalar (.int n))).map
          fun (key, atom) => (key, .ownScalarWrite atom)) }, none⟩ := by
  simp [Core.Closure.Class.storeFlatField, Core.Closure.Class.flatFieldOwner,
    ordinary, found, profile, overlay, bounded, bind, Except.bind, pure, Except.pure]

theorem readFlatField_stale {heap : Heap} {handle : LinkedClass} {field : String}
    (missing : heap.liveClassDefinition handle = none) :
    Core.Closure.Class.readFlatField heap handle field = .error .unsupportedClass := by
  cases name : Core.Closure.Class.ownedScalarName field <;>
    simp [Core.Closure.Class.readFlatField, Core.Closure.Class.flatFieldOwner, name, missing, bind, Except.bind] <;> rfl

theorem readFlatField_of_owner {heap : Heap} {handle live : LinkedClass} {field : String}
    {writes : Core.Closure.Class.Fields}
    (allowed : Core.Closure.Class.ownedScalarName field = true)
    (owner : Core.Closure.Class.flatFieldOwner heap handle = .ok (live, writes)) :
    Core.Closure.Class.readFlatField heap handle field =
      (Core.Closure.Class.observeScalarField heap live field).map Value.ofTupleElement := by
  simp [Core.Closure.Class.readFlatField, allowed, owner, bind, Except.bind]

theorem compareInOrder_leftFault (right : EStateM Stop Reached Value)
    (finish : Value → Value → EStateM Stop Reached Unit) (fault : Stop) (initial reached : Reached) :
    compareInOrder (fun _ => .error fault reached) right finish initial = .error fault reached := rfl

theorem compareInOrder_rightFault (left : Value)
    (finish : Value → Value → EStateM Stop Reached Unit) (fault : Stop) (initial before after : Reached) :
    compareInOrder (fun _ => .ok left before) (fun _ => .error fault after) finish initial = .error fault after := rfl

theorem compareInOrder_saved (finish : Value → Value → EStateM Stop Reached Unit)
    (saved expected : Value) (initial before after : Reached) :
    compareInOrder (fun _ => .ok saved before) (fun _ => .ok expected after) finish initial =
      finish saved expected after := rfl

theorem finishComparison_false {left expected : Int} (different : left ≠ expected) :
    finishComparison .discard (.int left) (.int expected) = .ok () ∧
      finishComparison .assert_ (.int left) (.int expected) = .error (.defined .assertionError) := by
  simp [finishComparison, bind, Except.bind, pure, Except.pure, Value.equalInt, different]
  rfl

theorem assertAfterGet_fault (read : Value → EStateM Stop Reached Value)
    (test : Value → EStateM Stop Reached Unit) (fault : Stop) (initial reached : Reached) :
    assertAfterGet (fun _ => .error fault reached) read test initial = .error fault reached := rfl

theorem assertAfterGet_return (read : Value → EStateM Stop Reached Value)
    (test : Value → EStateM Stop Reached Unit) (actual : Value) (initial reached : Reached) :
    assertAfterGet (fun _ => .ok actual reached) read test initial =
      (match read actual reached with
      | .ok field next => test field next
      | .error fault next => .error fault next) := by
  cases reachedRead : read actual reached <;> simp [assertAfterGet, bind, EStateM.bind, reachedRead]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor
