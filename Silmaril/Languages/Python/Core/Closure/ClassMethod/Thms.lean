module

public import Silmaril.Languages.Python.Core.Closure.ClassMethod.Defs

public section
namespace Silmaril.Languages.Python.Core.Closure.ClassMethod

theorem construct_function (heap : Heap) (fn : Function) :
    construct [.function fn] heap =
      .ok (.classMethod ⟨⟨heap.next⟩, fn⟩) (heap.allocate (.classMethod ⟨⟨heap.next⟩, fn⟩)).2 := rfl

theorem constructed_wrapped (heap : Heap) (fn : Function) :
    let wrapper : ClassMethod := ⟨⟨heap.next⟩, fn⟩
    wrapped? (heap.allocate (.classMethod wrapper)).2 wrapper = some fn := by
  simp [wrapped?, Heap.allocate, Heap.reserve, Heap.lookup]

theorem construct_scalar (heap : Heap) (value : Core.Module.Value) :
    construct [Value.ofScalar value] heap = .error .unsupportedPreparedCall heap := by
  cases value <;> rfl

theorem selectGet_live (heap : Heap) (wrapper : ClassMethod) (fn : Function)
    (live : wrapped? heap wrapper = some fn) :
    selectGet heap (.classMethod wrapper) = .ok (.classMethodAccess (.getter wrapper)) := by
  simp [selectGet, live]

theorem prepareGet_explicit (heap : Heap) (wrapper : ClassMethod) (fn : Function) (receiver : Value)
    (live : wrapped? heap wrapper = some fn) :
    prepareGet heap wrapper [receiver, .stockBuiltin .float] = .ok ⟨⟨heap.next⟩, fn, .float⟩ := by
  simp [prepareGet, live]
  rfl

theorem prepareGet_intFallback (heap : Heap) (wrapper : ClassMethod) (fn : Function) (n : Int)
    (live : wrapped? heap wrapper = some fn) :
    prepareGet heap wrapper [.int n, .none] = .ok ⟨⟨heap.next⟩, fn, .int⟩ := by
  simp [prepareGet, live]
  rfl

theorem prepareBound_allocated (heap : Heap) (fn : Function) (owner : ClassMethodOwner) :
    let method : BoundClassMethod := ⟨⟨heap.next⟩, fn, owner⟩
    prepareBound (heap.allocate (.classMethodAccess (.bound method))).2 method [] =
      .ok (fn, ownerValue owner) := by
  simp [prepareBound, Heap.allocate, Heap.reserve, Heap.lookup]
  rfl

end Silmaril.Languages.Python.Core.Closure.ClassMethod
