module

import Silmaril.Prelude.Erasure.Thms

/-! # Erasure regressions

Run `lake build --wfail +Silmaril.Prelude.Erasure.Tests`.
-/

namespace Silmaril.Erasure.Tests

universe u v
variable {α : Sort u} {E : Sort v}

-- A preferred instance exposes its marker and map even for an abstract carrier.
example [PreferredErasure α] : IsErased (ErasureOf α) := inferInstance
example [PreferredErasure α] : ErasureOf (ErasureOf α) = ErasureOf α := rfl
example [PreferredErasure α] (a : α) : erase (erase a) = erase a := rfl
example [PreferredErasure α] (a : α) : eraseTo (E := ErasureOf α) a = erase a := rfl

-- The built-in preferences agree definitionally with the direct instances.
example : ErasureOf ByteArray = Erased ByteArray := rfl
example : PreferredErasure.erasure (α := ByteArray) = Erasure.wrap := rfl
example {A : Type u} [IsErased A] : ErasureOf A = A := rfl
example {A : Type u} [IsErased A] : PreferredErasure.erasure (α := A) = Erasure.identity := rfl
example {A : Type u} [IsErased A] (a : A) : (erase a : A) = a := rfl
example {p : Prop} : ErasureOf p = p := rfl
example (x : Erased (Erased α)) : erase x = x := rfl
example (a : α) : (eraseTo a : Erased α) = Erased.mk a := rfl

-- A consumer can find an instance for the chosen carrier without a type ascription.
class ByteView (A : Type) where
  view : A → Erased ByteArray

instance : ByteView (Erased ByteArray) := ⟨id⟩

example (b : ByteArray) : ByteView.view (erase b) = Erased.mk b := rfl
example (x : Erased ByteArray) : ByteView.view (erase x) = x := rfl

-- An explicit result cannot make the preferred operation try the fallback.
example {A : Type u} [IsErased A] (a : A) : Erased A := by
  fail_if_success exact erase a
  exact eraseTo a

example (x : Erased ByteArray) : Erased (Erased ByteArray) := by
  fail_if_success exact erase x
  exact eraseTo x

-- Specializing a definition doesn't rerun instance search in its body.
def fixed {A : Type u} (a : A) := erase a
def deferred {A : Type u} [PreferredErasure A] (a : A) := erase a

example (x : Erased ByteArray) : fixed x = Erased.mk x := rfl
example (x : Erased ByteArray) : deferred x = x := rfl

-- The logical isomorphism is a typeclass proposition. The specific
-- equivalence attached to an erasure uses that instance's forward map.
example [Isomorphic α E] : Nonempty (α ≃ E) := inferInstance
example [Erasure α E] : IsErased E := Erasure.isErased α
example [Erasure α E] : Isomorphic α E := inferInstance
example [PreferredErasure α] : Isomorphic α (ErasureOf α) := inferInstance
example : Isomorphic (Erased ByteArray) (Erased (Erased ByteArray)) := inferInstance
example [Erasure α E] (a : α) : equiv α E a = eraseTo a := rfl
example [Erasure α E] (a : α) : (equiv α E).symm (eraseTo a) = a := by simp
example [Erasure α E] (e : E) : eraseTo ((equiv α E).symm e) = e := by simp

example [Subsingleton α] [Isomorphic α (Erased α)] : True := by
  fail_if_success have : IsErased α := inferInstance
  trivial

example : Erased.mk true ≠ Erased.mk false := by simp

-- On the pinned compiler the entire function body returns the dummy.
-- Match just this part of the IR, ignoring generated calling conventions.
/-- : ◾ := ret ◾ -/
#guard_msgs (trace, substring := true, whitespace := lax) in
set_option trace.compiler.ir.result true in
def eraseBytes (bs : ByteArray) : Erased ByteArray := erase bs

example (bs : ByteArray) : eraseBytes bs = Erased.mk bs := rfl
example (bs : ByteArray) : (eraseBytes bs).out = bs := Erased.out_mk bs
example (bs : ByteArray) : (equiv ByteArray (Erased ByteArray)).symm (erase bs) = bs :=
  symm_eraseTo bs

end Silmaril.Erasure.Tests
