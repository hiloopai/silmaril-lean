module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity

open Core.Closure (Failure FlatList Heap Value)
open Core.Closure.Executor (GlobalLookup)
open Core.Closure.ListSlice (contents)
open Core.Module.TupleDispatch (Element)

/-- Contents only witness that each reference is live in the checked domain.
They cannot make two distinct addresses identical. -/
theorem compare_exact (heap : Heap) (different : Bool) (left right : FlatList) (xs ys : List Element)
    (first : contents heap (.flatList left) = .ok xs) (second : contents heap (.flatList right) = .ok ys) :
    compare heap different (.flatList left) (.flatList right) = .ok ((left.address == right.address) != different) := by
  simp only [compare, first, second]
  rfl

/-- A failed comparison expression never reaches the raise. -/
theorem Guard.execute_testError {scope : Source.Scope} (guard : Guard scope) (globals : GlobalLookup)
    (classify : Value → ExceptionalTry.RaiseValue) (asText : Value → Option Core.Text)
    (heap reached : Heap) (failure : Failure) (test : guard.condition.evaluate globals heap = .error failure reached) :
    guard.execute globals classify asText heap = .error failure reached := by
  simp [Guard.execute, test]

/-- A false test keeps the reached list allocations and never resolves the
exception class or its argument. -/
theorem Guard.execute_false {scope : Source.Scope} (guard : Guard scope) (globals : GlobalLookup)
    (classify : Value → ExceptionalTry.RaiseValue) (asText : Value → Option Core.Text)
    (heap reached : Heap) (test : guard.condition.evaluate globals heap = .ok false reached) :
    guard.execute globals classify asText heap = .ok () reached := by
  simp [Guard.execute, test]

/-- The live branch uses the namespace at the reached heap, not an earlier
lookup or a synthetic exception class. -/
theorem Guard.execute_true {scope : Source.Scope} (guard : Guard scope) (globals : GlobalLookup)
    (classify : Value → ExceptionalTry.RaiseValue) (asText : Value → Option Core.Text)
    (heap reached : Heap) (test : guard.condition.evaluate globals heap = .ok true reached) :
    guard.execute globals classify asText heap = .error
      ((guard.branch.error (reached.lookupGlobal globals) classify asText).elim .unsupportedPreparedCall .defined) reached := by
  simp [Guard.execute, test]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity
