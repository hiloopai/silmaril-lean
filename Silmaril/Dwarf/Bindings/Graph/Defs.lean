module

public import Silmaril.Dwarf.Bindings.Projection.Defs

/-! # Pinned concrete DIE subtrees, DWARF 4/5 §§2.3 and 7.5 -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Graph

/-- Reflexive transitive closure of physical parent edges in the pinned unit.
References, including abstract origins, do not create parent edges. -/
inductive Below (pin : Info.Target) : Nat → Prop
  | root : Below pin pin.die.pos
  | child {pos d} : Below pin pos → d ∈ pin.owner.entries →
      d.parent = some pos → Below pin d.pos

/-- Visit entries in section order. The initial set contains the pinned root. -/
def visit : List Nat → List Info.Die → List Nat
  | seen, [] => seen
  | seen, d :: rest =>
    visit (if d.parent.any (fun p => seen.contains p) then d.pos :: seen else seen) rest

/-- Check saturation independently of the order in which the scan discovered nodes. -/
abbrev Closed (pin : Info.Target) (seen : List Nat) : Prop :=
  ∀ d ∈ pin.owner.entries, ∀ p ∈ d.parent.toList, p ∈ seen → d.pos ∈ seen

/-- An overlap anywhere in the pinned interval makes section-relative identities ambiguous. -/
abbrev Isolated (cat : Info.Catalog) (pin : Info.Target) : Prop :=
  ∀ u ∈ cat.units, u.header.id.objectId = pin.owner.header.id.objectId →
    u.header.id.space = .info → u = pin.owner ∨
    u.header.stop ≤ pin.owner.header.id.start ∨ pin.owner.header.stop ≤ u.header.id.start

/-- Check the catalog, exact unit and root contents before traversing. -/
def subtree (cat : Info.Catalog) (p : Info.Profile) (pin : Info.Target) :
    Result (List Info.Die) := do
  if !(cat.units.all (Info.DebugUnit.check p)) then throw .invalid
  if pin.owner.header.kind ≠ .compile then throw .unsupported
  let actual ← Projection.target cat (Projection.identity pin)
  if actual ≠ pin then throw .conflict
  if ¬ Isolated cat pin then throw .ambiguous
  let seen := visit [pin.die.pos] pin.owner.entries
  if ¬ Closed pin seen then throw .incomplete
  return pin.owner.entries.filter (fun d => seen.contains d.pos)

/-- Exact membership, with order and multiplicity bounded by the original unit. -/
def Exact (cat : Info.Catalog) (p : Info.Profile) (pin : Info.Target)
    (ds : List Info.Die) : Prop :=
  (∀ u ∈ cat.units, u.WellFormed p) ∧ pin.owner.header.kind = .compile ∧
  Info.AtDestination cat (.info pin.owner.header.id.objectId pin.die.pos) pin ∧
  Isolated cat pin ∧ ds.Sublist pin.owner.entries ∧
  ∀ d, d ∈ ds ↔ d ∈ pin.owner.entries ∧ Below pin d.pos

/-- A declaration flag is local to this DIE (§2.13). It never propagates along a link. -/
abbrev Declared (d : Info.Die) : Prop :=
  ∃ a ∈ (d.attribute 0x3c).toList, a.value ≠ .unsigned 0

inductive Role where
  | definition | declaration | call
  deriving DecidableEq, Repr

/-- Explicit data-object entries and standard call sites. Other tags are still traversed. -/
abbrev Role.Accepts (r : Role) (d : Info.Die) : Prop :=
  match r with
  | .definition => d.tag ∈ [0x34, 0x05, 0x27] ∧ ¬ Declared d
  | .declaration => d.tag ∈ [0x34, 0x05, 0x27] ∧ Declared d
  | .call => d.tag = 0x48

instance (r : Role) (d : Info.Die) : Decidable (r.Accepts d) := by
  cases r <;> unfold Role.Accepts <;> infer_instance

def idAt (pin : Info.Target) (d : Info.Die) : DieId := ⟨pin.owner.header.id.objectId, d.pos⟩

def ids (pin : Info.Target) (ds : List Info.Die) (r : Role) : List DieId :=
  (ds.filter fun d => decide (r.Accepts d)).map (idAt pin)

/-- Independent of the traversal, search key, PC and storage availability. -/
def Candidate (pin : Info.Target) (r : Role) (id : DieId) : Prop :=
  ∃ d ∈ pin.owner.entries, Below pin d.pos ∧ r.Accepts d ∧ idAt pin d = id

end Silmaril.Dwarf.Bindings.Graph
end
