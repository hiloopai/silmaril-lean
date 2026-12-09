module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership

open Core.Closure (Heap Value Failure LinkedClass)
open Core.Closure.Class.ProxyNamespace

theorem test_readFailure {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value)
    (plan : Test scope) (failure : Failure) (failed : read plan.receiver = .error failure) :
    test heap read plan = .error failure := by rw [test, failed]; rfl

theorem viewType_custom {heap : Heap} {owner live : LinkedClass}
    (found : heap.liveClassDefinition owner = some live) (custom : live.metaclass.isNone = false) :
    viewType heap (.linkedClass owner) = .error .unsupportedPreparedCall := by
  simp only [viewType, found, custom]; rfl

theorem test_default {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value)
    (plan : Test scope) {owner live : LinkedClass} (receiver : read plan.receiver = .ok (.linkedClass owner))
    (found : heap.liveClassDefinition owner = some live) (stock : live.metaclass.isNone = true) :
    test heap read plan = .ok (ViewType.mappingProxy.contains plan.key != plan.negated) := by
  simp only [test, receiver, bind, Except.bind, viewType, found, stock]; rfl

theorem runOwn_readFailure {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value)
    (plan : OwnTest scope) (failure : Failure) (failed : read plan.receiver = .error failure) :
    runOwn heap read plan = .error failure := by rw [runOwn, failed]; rfl

theorem runOwn_pass {scope : Source.Scope} (heap : Heap) (read : String → Except Failure Value)
    (plan : OwnTest scope) (receiver : Value) (found : read plan.receiver = .ok receiver)
    (present : ownContains heap receiver plan.key = .ok (!plan.negated)) :
    runOwn heap read plan = .ok () := by
  cases polarity : plan.negated <;> simp [runOwn, found, present, polarity, bind, Except.bind] <;> rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership
