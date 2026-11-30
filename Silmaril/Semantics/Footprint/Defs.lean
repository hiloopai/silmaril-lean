module

public import Mathlib.Basic.Rel

/-! Footprint operators can observe any carrier. Finite row inventories
supply one implementation. Key overlap and resolution are also available
for abstract set-valued observations. -/

@[expose] public section
namespace Silmaril.Semantics.Footprint

/-- Pull a view relation back along two supplied observation operators.
Carriers and observation types can differ across a relation. -/
def relOn {Source Target LeftView RightView : Type*}
    (observeSource : Source → LeftView) (observeTarget : Target → RightView)
    (relation : SetRel LeftView RightView) : SetRel Source Target :=
  Prod.map observeSource observeTarget ⁻¹' relation

/-- Definition keys record declared ownership, requirements demand keys, and
exports offer keys at the boundary. Each set can come from an abstract
operator, independently of any finite row representation. -/
structure Keys (Key : Type*) where
  definitions : Set Key
  requirements : Set Key
  exports : Set Key

def Keys.support {Key : Type*} (view : Keys Key) : Set Key :=
  view.definitions ∪ view.exports ∪ view.requirements

def Keys.Subset {Key : Type*} (view upper : Keys Key) : Prop :=
  view.definitions ⊆ upper.definitions ∧ view.requirements ⊆ upper.requirements ∧
    view.exports ⊆ upper.exports

/-- A union of key observations, preserving their definition, requirement
and export roles. -/
def Keys.merge {Key : Type*} (left right : Keys Key) : Keys Key where
  definitions := left.definitions ∪ right.definitions
  requirements := left.requirements ∪ right.requirements
  exports := left.exports ∪ right.exports

/-- Shared spellings can arise from any combination of observed roles. -/
def Keys.Shared {Key : Type*} (left right : Keys Key) : Set Key :=
  left.support ∩ right.support

def Keys.Disjoint {Key : Type*} (left right : Keys Key) : Prop :=
  ∀ key ∈ left.support, key ∉ right.support

/-- Roles and phases belong to the application. The receipt can carry
selected ports and evidence for the phase's resolution policy. -/
structure ResolutionPolicy (Key Role Phase Receipt : Type*) where
  roles : Phase → Role → Role → Prop
  permits : Phase → Role → Role → Key → Receipt → Prop

/-- A directed requirement-to-export resolution at one phase. Equal keys
identify a candidate. Role and receipt checks establish the resolution. -/
structure Resolution {Key Role Phase Receipt : Type*} (policy : ResolutionPolicy Key Role Phase Receipt)
    (phase : Phase) (consumer provider : Role) (left right : Keys Key) (key : Key)
    (receipt : Receipt) : Prop where
  required : key ∈ left.requirements
  offered : key ∈ right.exports
  roles : policy.roles phase consumer provider
  permitted : policy.permits phase consumer provider key receipt

/-- Finite observations with independent row types. A client can put port
identities, scope, contracts and resource annotations in the appropriate rows. -/
structure Rows (Member Definition Requirement Export Wire Resource : Type*) where
  members : List Member
  definitions : List Definition
  requirements : List Requirement
  exports : List Export
  wires : List Wire
  resources : List Resource

namespace Rows

variable {Member Definition Requirement Export Wire Resource : Type*}
local notation "View" => Rows Member Definition Requirement Export Wire Resource

/-- Project named rows to keys. An adapter supplies the key of each kind of
row. Abstract observations can supply `Keys` directly. -/
def keys {Key : Type*} (view : View) (definitionKey : Definition → Key)
    (requirementKey : Requirement → Key) (exportKey : Export → Key) : Keys Key where
  definitions := {key | ∃ row ∈ view.definitions, definitionKey row = key}
  requirements := {key | ∃ row ∈ view.requirements, requirementKey row = key}
  exports := {key | ∃ row ∈ view.exports, exportKey row = key}

/-- Inclusion of observations up to row order and multiplicity. -/
def Subset (view upper : View) : Prop :=
  view.members ⊆ upper.members ∧ view.definitions ⊆ upper.definitions ∧
    view.requirements ⊆ upper.requirements ∧ view.exports ⊆ upper.exports ∧
    view.wires ⊆ upper.wires ∧ view.resources ⊆ upper.resources

/-- Row union in left order followed by rows specific to the right. -/
def mergeRows {Row : Type*} [DecidableEq Row] (left right : List Row) : List Row :=
  left ++ right.filter (· ∉ left)

variable [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
  [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]

def merge (left right : View) : View where
  members := mergeRows left.members right.members
  definitions := mergeRows left.definitions right.definitions
  requirements := mergeRows left.requirements right.requirements
  exports := mergeRows left.exports right.exports
  wires := mergeRows left.wires right.wires
  resources := mergeRows left.resources right.resources

/-- Each operand and their union must pass the same application profile. -/
def Compatible (valid : View → Prop) (left right : View) : Prop :=
  valid left ∧ valid right ∧ valid (left.merge right)

/-- For a merge-closed profile, the row union of valid views is valid whenever
they have a valid common upper bound. -/
def MergeClosed (valid : View → Prop) : Prop :=
  ∀ {left right upper}, valid left → valid right → valid upper →
    left.Subset upper → right.Subset upper → valid (left.merge right)

instance (valid : View → Prop) [DecidablePred valid] (left right : View) :
    Decidable (Compatible valid left right) := by
  unfold Compatible
  infer_instance

structure Join (valid : View → Prop) (left right : View) : Type where
  compatible : Compatible valid left right

def Join.view {valid : View → Prop} {left right : View} (_join : Join valid left right) : View :=
  left.merge right

def join? (valid : View → Prop) [DecidablePred valid] (left right : View) :
    Option (Join valid left right) :=
  if h : Compatible valid left right then some ⟨h⟩ else none

end Rows
end Silmaril.Semantics.Footprint
