module

public import Silmaril.Prelude.CLayout.Defs

/-! # C discriminants

The closed tag forgets constructor payloads. Only the tag has an inverse
on valid integer codes. No law requires reconstructing the original value.
-/

@[expose] public section

namespace Silmaril
universe u v

/-- A projection and a partial bijection between tags and their integer codes. -/
class CEnum (T : Type u) where
  Tag : Type
  Code : Type
  project : T → Tag
  encode : Tag → Code
  decode : Code → Option Tag
  decode_encode (t : Tag) : decode (encode t) = some t
  encode_decode {c : Code} {t : Tag} : decode c = some t → encode t = c

namespace CEnum

attribute [reducible] Tag Code

variable {T : Type u} [CEnum T]

theorem encode_injective : Function.Injective (encode (T := T)) := by
  intro a b h
  simpa only [decode_encode, Option.some.injEq] using congrArg (decode (T := T)) h

/-- Closed tag equality needs only integer equality. -/
@[instance_reducible] def decidableTagEq (T : Type u) [CEnum T] [DecidableEq (Code T)] :
    DecidableEq (Tag T) := fun a b =>
  decidable_of_iff (encode a = encode b) ⟨fun h => encode_injective h, congrArg encode⟩

/-- Extract just the integer discriminant. -/
def flatten (x : T) : Code T := encode (project x)

def Valid (T : Type u) [CEnum T] (c : Code T) : Prop := (decode c).isSome

instance (c : Code T) : Decidable (Valid T c) := inferInstanceAs (Decidable (decode c).isSome)

@[implicit_reducible] def Closed (T : Type u) [CEnum T] := {c : Code T // Valid T c}

instance [DecidableEq (Code T)] : DecidableEq (Closed T) :=
  inferInstanceAs (DecidableEq {c : Code T // Valid T c})

instance : CoeOut (Closed T) (Code T) := ⟨Subtype.val⟩

instance [CLayout.HasType (Code T)] : CLayout.HasType (Closed T) :=
  ⟨CLayout.HasType.ty (Code T)⟩

def toClosed (t : Tag T) : Closed T :=
  ⟨encode t, by simp [Valid, decode_encode]⟩

instance : Coe T (Closed T) := ⟨fun x => toClosed (project x)⟩

def ofClosed (c : Closed T) : Tag T := (decode c.val).get c.property

/-- An open discriminant preserves every integer, including reserved codes. -/
structure Open (T : Type u) [CEnum T] where
  raw : Code T

instance [DecidableEq (Code T)] : DecidableEq (Open T) := fun x y =>
  decidable_of_iff (x.raw = y.raw) ⟨congrArg Open.mk, congrArg Open.raw⟩

def Open.known? (c : Open T) : Option (Tag T) := decode c.raw

def toOpen (x : T) : Open T := ⟨flatten x⟩

instance : Coe T (Open T) := ⟨toOpen⟩
instance : CoeOut (Open T) (Code T) := ⟨Open.raw⟩
instance [CLayout.HasType (Code T)] : CLayout.HasType (Open T) :=
  ⟨CLayout.HasType.ty (Code T)⟩

/-- Reuse a tag vocabulary without assuming an inverse for the payload projection. -/
abbrev pullback {U : Type v} (e : CEnum T) (f : U → T) : CEnum U :=
  { e with project := fun x => e.project (f x) }

/-- Enumerate the closed tags. A payload source need not inhabit every arm,
and many source values can project to the same tag. -/
class Ordinal (T : Type u) [CEnum T] where
  count : Nat
  tagAt : Fin count → Tag T
  index : Tag T → Fin count
  name : Tag T → String
  tagAt_index (t : Tag T) : tagAt (index t) = t
  index_tagAt (i : Fin count) : index (tagAt i) = i

/-- A stored closed enumeration has exactly the values of its tags and
the C type of its codes. A payload projection alone supplies neither law. -/
class Stored (T : Type) [CEnum T] [CLayout.HasType T] [CLayout.HasType (Code T)] where
  restore : Tag T → T
  restore_project (x : T) : restore (project x) = x
  project_restore (t : Tag T) : project (restore t) = t
  type_eq : CLayout.HasType.ty T = CLayout.HasType.ty (Code T)

/-- The projected source and its stored tag share one enumeration. -/
abbrev Ordinal.pullback {U : Type v} [o : Ordinal T] (f : U → T) :
    @Ordinal U (CEnum.pullback (inferInstanceAs (CEnum T)) f) :=
  @Ordinal.mk U (CEnum.pullback (inferInstanceAs (CEnum T)) f) o.count
    o.tagAt o.index o.name o.tagAt_index o.index_tagAt

/-- Reuse a certified decoder, for example the arm lookup of a tagged union.
The supplied projection, codes and decoder are retained definitionally. -/
abbrev ofDecoder {U : Type v} {α β : Type} (variant : U → α)
    (value : α → β) (index? : β → Option α)
    (spec : ∀ c i, index? c = some i ↔ value i = c) : CEnum U where
  Tag := α
  Code := β
  project := variant
  encode := value
  decode := index?
  decode_encode i := (spec _ i).mpr rfl
  encode_decode h := (spec _ _).mp h

/-- Look up a code using the same encoding function used for flattening. -/
def lookup {α β : Type} [DecidableEq β] (code : α → β) (tags : List α) (c : β) : Option α :=
  tags.find? fun a => decide (code a = c)

/-- A finite decoder needs one computation proof per tag. The reverse law
holds for all inputs by the specification of list search. -/
abbrev ofList {α β : Type} [DecidableEq β] (code : α → β) (tags : List α)
    (h : ∀ a, lookup code tags (code a) = some a) : CEnum α where
  Tag := α
  Code := β
  project := id
  encode := code
  decode := lookup code tags
  decode_encode := h
  encode_decode {c} {_} h := of_decide_eq_true
    (List.find?_some (p := fun a => decide (code a = c)) h)

/-- Inclusion is between closed vocabularies with the same integer kind.
It does not convert payloads or reassign any numeric codes. -/
structure Subset (S : Type v) (T : Type u) [CEnum S] [CEnum T] : Prop where
  same : Code S = Code T
  includes (t : Tag S) : Valid T (cast same (encode t))

namespace Subset

variable {S : Type v} [CEnum S]

def widen (h : Subset S T) (t : Tag S) : Tag T :=
  ofClosed ⟨cast h.same (encode t), h.includes t⟩

def narrow? (h : Subset S T) (t : Tag T) : Option (Tag S) :=
  decode (cast h.same.symm (encode t))

end Subset
end CEnum
end Silmaril
