module

public import Mathlib.Order.Basic

/-!
# Relating logical calls to fragment states

An input may include a snapshot of caller state. An output can be a
dependent sum of exit labels and payloads. Decoding may depend on the
logical input and *both* fragment states.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function

universe a b x y

structure Representation (A : Type a) (B : Type b) (X : Type x) (Y : Type y) where
  entry : A → X → Prop
  decode : A → X → Y → B → Prop

namespace Representation

variable {A : Type a} {B : Type b} {X : Type x} {Y : Type y} (C : Representation A B X Y)

def encodable (a : A) : Prop := ∃ x, C.entry a x

def lowerPre (p : A → Prop) (x : X) : Prop := ∃ a, C.entry a x ∧ p a

/-- A fragment precondition must hold for every representation. This
predicate alone does not imply that a representation exists. -/
def liftPre (u : X → Prop) (a : A) : Prop := ∀ x, C.entry a x → u x

/-- Reject a concrete exit with no interpretation. If the interpretation
is ambiguous, every decoded result must satisfy the postcondition. -/
def accepts (a : A) (q : B → Prop) (x : X) (y : Y) : Prop :=
  (∃ b, C.decode a x y b) ∧ ∀ b, C.decode a x y b → q b

/-- Keep the original precondition as a guard. Several calls, including
different caller ghosts, may share a fragment entry state. -/
def lowerPost (p : A → Prop) (q : A → B → Prop) (x : X) (y : Y) : Prop :=
  ∀ a, C.entry a x → p a → C.accepts a (q a) x y

/-- Possible observations of a concrete relation. Decodability cannot
be inferred from this image. -/
def liftPost (r : X → Y → Prop) (a : A) (b : B) : Prop :=
  ∃ x y, C.entry a x ∧ r x y ∧ C.decode a x y b

def Covers (p : A → Prop) (r : X → Y → Prop) : Prop :=
  ∀ a x y, p a → C.entry a x → r x y → ∃ b, C.decode a x y b

/-- An encoding shared by no other logical input. -/
def Exclusive (a : A) (x : X) : Prop := C.entry a x ∧ ∀ a', C.entry a' x → a' = a

/-- A concrete pair isolating one logical call and one result. -/
def Isolates (a : A) (b : B) (x : X) (y : Y) : Prop :=
  C.Exclusive a x ∧ C.decode a x y b ∧ ∀ b', C.decode a x y b' → b' = b

/-- A logical argument determines one concrete entry. -/
def DeterminesEntry (x : X) (a : A) : Prop :=
  C.entry a x ∧ ∀ x', C.entry a x' → x' = x

/-- Some observations can determine both endpoints even without a
one-to-one encoding of arguments. -/
def DeterminesPair (x : X) (y : Y) (a : A) (b : B) : Prop :=
  C.entry a x ∧ C.decode a x y b ∧
    ∀ x' y', C.entry a x' → C.decode a x' y' b → x' = x ∧ y' = y

end Representation

export Representation (lowerPre lowerPost liftPre liftPost)

end Silmaril.Logic.Hoare.Function
