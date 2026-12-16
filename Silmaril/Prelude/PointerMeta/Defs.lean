module

public import Init.Data.List.FinRange

/-! # Pointer occurrences in declared object storage -/

@[expose] public section
namespace Silmaril

namespace PointerMeta

/-- Direct means the slot itself is a pointer. Indirect means some by-value
subobject is a pointer. Neither case follows the pointer's target. -/
inductive Info where
  | unknown | free | direct | indirect
  deriving DecidableEq, Repr

def Info.hasPointer : Info → Bool
  | .direct | .indirect => true
  | .unknown | .free => false

/-- A field may supply missing metadata. It may not replace a known classification. -/
def Info.Refines (base field : Info) : Prop := base = .unknown ∨ field = base

/-- Containment under one by-value layer. Also describes the declared element
of an array independently of how many elements are actually stored. -/
def Info.nested : Info → Info
  | .direct | .indirect => .indirect
  | .unknown => .unknown
  | .free => .free

def Info.array (elem : Info) (count : Nat) : Info :=
  if count = 0 then .free else elem.nested

/-- Positions are declaration indices, even for coincident union offsets. -/
structure Fields (n : Nat) where
  info : Fin n → Info

namespace Fields

variable {n : Nat} (fs : Fields n)

def indices (p : Info → Bool) : List (Fin n) :=
  (List.finRange n).filter fun i => p (fs.info i)

def direct := fs.indices (· == .direct)
def indirect := fs.indices (· == .indirect)
def either := fs.indices Info.hasPointer
def unknown := fs.indices (· == .unknown)

/-- Existential containment over fields or union alternatives. A known
pointer dominates unknown siblings. Freedom requires every slot to be free. -/
def summary : Info :=
  let xs := List.ofFn fs.info
  if xs.any Info.hasPointer then .indirect
  else if xs.all (· == .free) then .free
  else .unknown

end Fields

/-- The inferred answer carries a proof for its branch of the decision. -/
class CheckResult (query : Prop) (answer : outParam Bool) : Prop where
  agrees : if answer then query else ¬query

instance (priority := low) (query : Prop) [Decidable query] : CheckResult query (decide query) :=
  ⟨by split <;> simp_all⟩

/-- Only a positive answer unifies with Check. Abstract queries can also
supply a proof directly without reducing a decision procedure. -/
abbrev Check (query : Prop) := CheckResult query true

theorem Check.proof {q : Prop} (h : Check q) : q := h.agrees
theorem Check.ofProof {q : Prop} (h : q) : Check q := ⟨h⟩

instance (q : Prop) [Decidable q] : Decidable (Check q) :=
  decidable_of_iff q ⟨Check.ofProof, Check.proof⟩

end PointerMeta

universe u

/-- Classification in the declared storage interpretation of this type. -/
class HasPointerInfo (T : Type u) where
  info : PointerMeta.Info

abbrev pointerInfo (T : Type u) [HasPointerInfo T] := HasPointerInfo.info T

/-- Positive evidence is required. Failure to find metadata is never evidence. -/
abbrev PointerFree (T : Type u) [HasPointerInfo T] := PointerMeta.Check (pointerInfo T = .free)

theorem PointerFree.free (T : Type u) [HasPointerInfo T] [h : PointerFree T] :
    pointerInfo T = .free := PointerMeta.Check.proof h

theorem PointerFree.ofFree (T : Type u) [HasPointerInfo T] (h : pointerInfo T = .free) :
    PointerFree T := PointerMeta.Check.ofProof h

/-- Discharge a closed pointer-freedom query by kernel reduction. -/
theorem pointerFree (T : Type u) [HasPointerInfo T] (h : PointerFree T := by decide +kernel) :
    PointerFree T := h

/-- The successful branch carries a proof. Unknown metadata fails the check. -/
def pointerFree? (T : Type u) [HasPointerInfo T] : Option (PLift (PointerFree T)) :=
  if h : PointerFree T then some ⟨h⟩ else none

namespace PointerMeta

/-- Only an individual child lookup can fall back to unknown. Keep this
parameter on generated instances to use the caller's selected evidence. -/
class Child (U : Type) where
  evidence : HasPointerInfo U

instance (U : Type) [e : HasPointerInfo U] : Child U := ⟨e⟩
instance (priority := low) (U : Type) : Child U := ⟨⟨.unknown⟩⟩

variable {n : Nat} (types : Fin n → Type u) [∀ i, HasPointerInfo (types i)]

def Fields.ofTypes : Fields n := ⟨fun i => pointerInfo (types i)⟩

/-- Explicit overrides are checked against the selected child instances. -/
structure TypedFields extends Fields n where
  refines : ∀ i, (pointerInfo (types i)).Refines (info i)

def TypedFields.ofTypes : TypedFields types :=
  ⟨Fields.ofTypes types, fun _ => .inr rfl⟩

end PointerMeta
end Silmaril
