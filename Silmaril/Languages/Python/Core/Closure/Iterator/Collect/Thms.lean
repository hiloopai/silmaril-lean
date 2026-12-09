module

public import Silmaril.Languages.Python.Core.Closure.Iterator.Collect.Defs

public section

namespace Silmaril.Languages.Python.Core.Closure.Executor.IdentityList

theorem fill_cutoff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator : Value) (result : FlatList) (heap : H) :
    fill ops globals table iterator result 0 heap = .error .unsupportedPreparedCall heap := rfl

/-- A yielded item reaches the append in the post-resume heap; only a
successful append permits the next advance. -/
theorem fill_append {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator item : Value) (result : FlatList) (fuel : Nat) (heap resumed appended : H)
    (pulled : advanceIteratorWith ops globals heap iterator table = .ok item resumed)
    (stored : commitFlatListCall ops resumed .append result item = .ok .none appended) :
    fill ops globals table iterator result (fuel + 1) heap = fill ops globals table iterator result fuel appended := by
  simp [fill, pulled, stored]

theorem fill_exhausted {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator : Value) (result : FlatList) (fuel : Nat) (heap reached : H)
    (pulled : advanceIteratorWith ops globals heap iterator table = .error stopGenerator reached) :
    fill ops globals table iterator result (fuel + 1) heap = .ok (.flatList result) reached := by
  rw [fill, pulled]
  rfl

theorem EqualityCall.prepare_callee_error {H ε V : Type} (ops : Preparation H)
    (globals : GlobalLookup) (table : CodeTable) (read : String → EStateM ε H V)
    (asValue : V → Option Value) (fault : Failure → ε) (plan : EqualityCall)
    (before reached : H) (error : ε)
    (missing : read EqualityCall.callee before = .error error reached) :
    plan.prepare ops globals table read asValue fault before = .error error reached := by
  simp [EqualityCall.prepare, Bind.bind, EStateM.bind, missing]

theorem EqualityCall.prepare_left_error {H ε V : Type} (ops : Preparation H)
    (globals : GlobalLookup) (table : CodeTable) (read : String → EStateM ε H V)
    (asValue : V → Option Value) (fault : Failure → ε) (plan : EqualityCall)
    (before saved reached : H) (callee : V) (error : ε)
    (resolved : read EqualityCall.callee before = .ok callee saved)
    (missing : read plan.left saved = .error error reached) :
    plan.prepare ops globals table read asValue fault before = .error error reached := by
  simp [EqualityCall.prepare, Bind.bind, EStateM.bind, resolved, missing]

theorem EqualityCall.prepare_source_error {H ε V : Type} (ops : Preparation H)
    (globals : GlobalLookup) (table : CodeTable) (read : String → EStateM ε H V)
    (asValue : V → Option Value) (fault : Failure → ε) (plan : EqualityCall)
    (before saved supplied reached : H) (callee left : V) (error : ε)
    (resolved : read EqualityCall.callee before = .ok callee saved)
    (first : read plan.left saved = .ok left supplied)
    (missing : read plan.iterable supplied = .error error reached) :
    plan.prepare ops globals table read asValue fault before = .error error reached := by
  simp [EqualityCall.prepare, Bind.bind, EStateM.bind, resolved, first, missing]

end Silmaril.Languages.Python.Core.Closure.Executor.IdentityList
