module

public import Init.Data.List

/-!
# Immutable nominal records

Gray et al., Sail guide (March 15, 2017), §§4.1, 5.6 and 6.2.
See [the profile](../../../../../docs/projects/systems/sail/sail-records.md) for
the flat primitive subset and the boundary with source typing.
-/

@[expose] public section

namespace Silmaril.Sail.Structured.Records

/-- Identity and ordered, distinct labels from one record declaration. -/
structure Layout where
  name : String
  labels : List String
  unique : labels.Nodup

def Layout.make? (name : String) (labels : List String) : Option Layout :=
  if h : labels.Nodup then some ⟨name, labels, h⟩ else none

/-- Field witnesses belong to a nominal layout. The associated schema
determines the type of the field. -/
structure Field (l : Layout) where
  label : String
  declared : label ∈ l.labels
  deriving DecidableEq

def Layout.find? (l : Layout) (label : String) : Option (Field l) :=
  if h : label ∈ l.labels then some ⟨label, h⟩ else none

/-- Check names in a full record initializer. This leaves the written
order of any accompanying expressions untouched. -/
def Layout.checkLabels (l : Layout) (labels : List String) : Bool :=
  labels.isPerm l.labels

/-- Type assignment for every declared field. -/
structure Schema (K : Type) where
  layout : Layout
  code : Field layout → K

/-- The caller chooses a universe of scalar codes, excluding records. -/
abbrev PrimitiveSchema (S : Type) := Schema S

/-- General fields may themselves contain nominal records. -/
inductive Code (S : Type) where
  | scalar (s : S)
  | record (layout : Layout) (fields : Field layout → Code S)

abbrev GeneralSchema (S : Type) := Schema (Code S)

variable {S K : Type}

def GeneralSchema.asCode (s : GeneralSchema S) : Code S :=
  .record s.layout s.code

/-- Values for scalar or nested fields. The type index retains the
declaration identity even when two records have identical members. -/
inductive Value (V : S → Type) : Code S → Type where
  | scalar {s : S} (v : V s) : Value V (.scalar s)
  | record {l : Layout} {types : Field l → Code S}
      (values : (f : Field l) → Value V (types f)) : Value V (.record l types)

/-- A total typed assignment. Use the scalar family for primitive
schemas and `Value V` for general schemas. -/
structure Record (s : Schema K) (V : K → Type) where
  get : (f : Field s.layout) → V (s.code f)

/-- Specify a single-field replacement solely by observations of the two records. -/
def Record.Replaces {s : Schema K} {V : K → Type} (before : Record s V)
    (f : Field s.layout) (v : V (s.code f)) (after : Record s V) : Prop :=
  after.get f = v ∧ ∀ g, g ≠ f → after.get g = before.get g

/-- Replace one field without changing the input record. -/
def Record.set {s : Schema K} {V : K → Type} (r : Record s V)
    (f : Field s.layout) (v : V (s.code f)) : Record s V :=
  ⟨fun g => if h : f = g then h ▸ v else r.get g⟩

/-- Pack and project a nested record without losing its schema. -/
def Record.pack {s : GeneralSchema S} {V : S → Type}
    (r : Record s (Value V)) : Value V s.asCode :=
  .record r.get

def Value.unpack {s : GeneralSchema S} {V : S → Type} :
    Value V s.asCode → Record s (Value V)
  | .record values => ⟨values⟩

/-- Embed a primitive schema by wrapping its leaf codes. The field
witnesses are shared because the layout is unchanged. -/
def PrimitiveSchema.embed (s : PrimitiveSchema S) : GeneralSchema S :=
  ⟨s.layout, fun f => .scalar (s.code f)⟩

def Record.embed {s : PrimitiveSchema S} {V : S → Type}
    (r : Record s V) : Record s.embed (Value V) :=
  ⟨fun f => .scalar (r.get f)⟩

end Silmaril.Sail.Structured.Records
