module

public import Silmaril.Wasm.Wax.Full.Elab.Handlers.Defs

public section

/-! # Handlers elaboration: properties of the subtyping it decides

The lane decides reference subtyping itself on the abstract heap types and on
continuation types (`heapSub`). Every value it returns is either `some` answer or
`none`, which means "ask the gc lane". On the part it decides:
* `absSub` is a preorder on the abstract heap types;
* every reference type is a subtype of itself;
* a declared continuation type is below `cont` and above `nocont`, and below no
  other abstract heap type.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Handlers

theorem absSub_trans {a b c : HeapType} (hab : absSub a b) (hbc : absSub b c) : absSub a c := by
  cases a <;> cases b <;> cases c <;> simp_all [absSub]

theorem refSub_refl (isCont : String → Bool) (r : RefType) : refSub isCont r r = some true := by
  obtain ⟨n, t⟩ := r
  cases n <;> cases t <;> simp [refSub, heapSub, absSub, declared?]

theorem heapSub_cont {isCont : String → Bool} {x : Ident} (h : isCont x.desc) (b : HeapType)
    (hb : declared? b = none) : heapSub isCont (.type_ x) b = some (b == .cont) := by
  cases b <;> simp_all [heapSub, declared?]

theorem heapSub_noCont {isCont : String → Bool} {x : Ident} (h : isCont x.desc) :
    heapSub isCont .noCont (.type_ x) = some true := by
  simp [heapSub, declared?, h]

end Silmaril.Wasm.Wax.Full.Elab.Handlers
