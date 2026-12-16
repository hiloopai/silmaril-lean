module

public import Silmaril.Prelude.TypeFamily.Defs

/-! # Value reflection indexed by a tag vocabulary

Tags and payload types are independent of the carrier, storage and byte policy.
Weak operations require neither names, finite cardinality nor inverse laws.
-/

@[expose] public section
namespace Silmaril.ValueFamily

universe k u v w
variable {Fam : Type k} {T : Type w}

/-- A descriptor chooses an interpretation. Other keys can share the same tags. -/
class Family (F : Fam) where
  Tag : Type u
  type : Tag → Type v

/-- Uniform interpretation of all values of one descriptor type. -/
class FamilyClass (Fam : Type k) where
  Tag : Fam → Type u
  type : (F : Fam) → Tag F → Type v

/-- A single descriptor for a declaration and role, usable as an ordinary value. -/
structure Descriptor (Owner : Type w) (role : String) : Type where

abbrev FamilyClass.const (Fam : Type k) (τ : Type u) (types : τ → Type v) : FamilyClass Fam :=
  ⟨fun _ => τ, fun _ => types⟩

instance (priority := low) FamilyClass.family [c : FamilyClass Fam] (F : Fam) : Family F :=
  ⟨c.Tag F, c.type F⟩

abbrev Tag (F : Fam) [Family F] := Family.Tag F
abbrev El (F : Fam) [Family F] (t : Tag F) := Family.type (F := F) t

abbrev family (F : Fam) [Family F] : TypeFamily (Tag F) := ⟨El F⟩

class Labels (F : Fam) [Family F] where
  label? : Tag F → Option String

class LabelsFamilyClass (Fam : Type k) [FamilyClass Fam] where
  labels : (F : Fam) → Labels F

instance (priority := low) [FamilyClass Fam] [c : LabelsFamilyClass Fam] (F : Fam) : Labels F :=
  c.labels F

abbrev label? (F : Fam) [Family F] [Labels F] (t : Tag F) := Labels.label? (F := F) t

/-- Declaration order may differ from an external ordering of the tags. -/
class Ordered (F : Fam) [Family F] where
  count : Nat
  toFin : Tag F → Fin count
  fromFin : Fin count → Tag F
  from_to : ∀ t, fromFin (toFin t) = t
  to_from : ∀ i, toFin (fromFin i) = i

class OrderedFamilyClass (Fam : Type k) [FamilyClass Fam] where
  ordered : (F : Fam) → Ordered F

instance (priority := low) [FamilyClass Fam] [c : OrderedFamilyClass Fam] (F : Fam) : Ordered F :=
  c.ordered F

abbrev toFin (F : Fam) [Family F] [Ordered F] (t : Tag F) := Ordered.toFin (F := F) t
abbrev fromFin (F : Fam) [Family F] [Ordered F] (i : Fin (Ordered.count F)) :=
  Ordered.fromFin (F := F) i

theorem Ordered.toFin_injective (F : Fam) [Family F] [Ordered F] {s t : Tag F}
    (h : ValueFamily.toFin F s = ValueFamily.toFin F t) : s = t :=
  (Ordered.from_to s).symm.trans ((congrArg (ValueFamily.fromFin F) h).trans (Ordered.from_to t))

instance (priority := low) Ordered.decEq (F : Fam) [Family F] [Ordered F] : DecidableEq (Tag F) :=
  fun s t => decidable_of_iff (ValueFamily.toFin F s = ValueFamily.toFin F t)
    ⟨toFin_injective F, congrArg (ValueFamily.toFin F)⟩

abbrev Tuple (F : Fam) [Family F] := (t : Tag F) → El F t
abbrev Payload (F : Fam) [Family F] := Sigma (El F)

class ProjectFieldTo (T : Type w) (F : Fam) [Family F] (t : Tag F) (U : Type v) where
  project : T → U

abbrev ProjectField (T : Type w) (F : Fam) [Family F] (t : Tag F) :=
  ProjectFieldTo T F t (El F t)

abbrev projectField (F : Fam) [Family F] (t : Tag F) [ProjectField T F t] (x : T) : El F t :=
  ProjectFieldTo.project (F := F) t x

class Intersection (T : Type w) (F : Fam) [Family F] where
  project : (t : Tag F) → T → El F t

abbrev project (F : Fam) [Family F] [Intersection T F] (t : Tag F) (x : T) : El F t :=
  Intersection.project (F := F) t x

/-- Family-wide field access. Per-tag operations can instead use ProjectField. -/
abbrev GetField (T : Type w) (F : Fam) [Family F] := Intersection T F

abbrev getField (F : Fam) [Family F] [GetField T F] (t : Tag F) (x : T) : El F t :=
  project F t x

instance (priority := low) {F : Fam} [Family F] [Intersection T F] (t : Tag F) :
    ProjectField T F t := ⟨project F t⟩

abbrev fields (F : Fam) [Family F] [Intersection T F] (x : T) : Tuple F :=
  fun t => project F t x

/-- Successful assembly is exact. Every reflected value supplies an admissible tuple. -/
class PartialProduct (T : Type w) (F : Fam) [Family F] [Intersection T F] where
  assemble? : Tuple F → Option T
  project_assemble? : ∀ f x, assemble? f = some x → ∀ t, project F t x = f t
  assemble?_project : ∀ x, assemble? (fields F x) = some x

class Product (T : Type w) (F : Fam) [Family F] [Intersection T F] where
  assemble : Tuple F → T
  project_assemble : ∀ f t, project F t (assemble f) = f t
  assemble_project : ∀ x, assemble (fields F x) = x

class InjectVariantFrom (T : Type w) (F : Fam) [Family F] (t : Tag F) (U : Type v) where
  inject : U → T

abbrev InjectVariant (T : Type w) (F : Fam) [Family F] (t : Tag F) :=
  InjectVariantFrom T F t (El F t)

abbrev injectVariant (F : Fam) [Family F] (t : Tag F) [InjectVariant T F t] (a : El F t) : T :=
  InjectVariantFrom.inject (F := F) t a

/-- Constructors may have overlapping images. -/
class Union (T : Type w) (F : Fam) [Family F] where
  inject : (t : Tag F) → El F t → T

abbrev inject (F : Fam) [Family F] [Union T F] (t : Tag F) (a : El F t) : T :=
  Union.inject (F := F) t a

instance (priority := low) {F : Fam} [Family F] [Union T F] (t : Tag F) :
    InjectVariant T F t := ⟨inject F t⟩

/-- Recovery assumes the caller knows the arm. Other inputs are unconstrained. -/
class KnownArm (T : Type w) (F : Fam) [Family F] [Union T F] where
  recover? : (t : Tag F) → T → Option (El F t)
  recover_inject : ∀ t a, recover? t (inject F t a) = some a

class GetTag (T : Type w) (F : Fam) [Family F] where
  getTag : T → Tag F

abbrev getTag (F : Fam) [Family F] [GetTag T F] (x : T) : Tag F :=
  GetTag.getTag (F := F) x

/-- Discovery agrees with every constructor. This alone does not recover payloads. -/
class LawfulTag (T : Type w) (F : Fam) [Family F] [Union T F] [GetTag T F] : Prop where
  getTag_inject : ∀ t a, getTag F (inject F t a : T) = t

class Variant (T : Type w) (F : Fam) [Family F] [GetTag T F] where
  payload : (x : T) → El F (getTag F x)

abbrev unpack (F : Fam) [Family F] [GetTag T F] [Variant T F] (x : T) : Payload F :=
  ⟨getTag F x, Variant.payload (F := F) x⟩

abbrev pack (F : Fam) [Family F] [Union T F] (s : Payload F) : T := inject F s.1 s.2

/-- Two-sided inverse between values and the dependent sum of payloads. -/
class Coproduct (T : Type w) (F : Fam) [Family F]
    [Union T F] [GetTag T F] [Variant T F] : Prop where
  unpack_inject : ∀ t a, unpack F (inject F t a : T) = ⟨t, a⟩
  inject_unpack : ∀ (x : T), pack F (unpack F x) = x

end Silmaril.ValueFamily
