module

public import Silmaril.Dwarf.Bindings.Graph.Defs

/-! # Complete explicit local and call slices for one physical subprogram -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Slice

/-- Declarations are inventoried separately. They are never storage definitions. -/
structure Rows where
  locals : List Binding
  calls : List CallSite
  declarations : List DieId
  deriving DecidableEq, Repr

def Rows.ids (rows : Rows) : Graph.Role → List DieId
  | .definition => rows.locals.map (fun b => b.entity.die)
  | .call => rows.calls.map CallSite.die
  | .declaration => rows.declarations

/-- Every referenced object belongs directly to the source subprogram of the
innermost logical frame. A sibling of the concrete object cannot impersonate it. -/
abbrev Attached (b : Binding) (s : Info.Target) : Prop :=
  ∃ f ∈ b.owner.frames.head?.toList, f.die ≠ f.source ∧
    s.owner.header.id.objectId = f.source.object ∧ s.die.parent = some f.source.offset ∧
    ∃ d ∈ s.owner.entries, d.pos = f.source.offset ∧ d.tag = 0x2e

def Linked (cat : Info.Catalog) (b : Binding) : Prop :=
  ∃ t ps, Info.AtDestination cat (.info b.entity.die.object b.entity.die.offset) t ∧
    Projection.Follows cat t ps ∧ b.entity.source = Projection.identity (Projection.terminal t ps) ∧
    ∀ s ∈ ps, Attached b s

def project (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (id : DieId) : Result Binding := do
  let b ← projectLocal cat p tables id
  let t ← Projection.target cat id
  let ps ← Projection.chain cat t
  if b.entity ≠ ⟨id, Projection.identity (Projection.terminal t ps)⟩ then throw .conflict
  if ps.any (fun s => s.owner.entries.any (fun d =>
      s.die.parent == some d.pos && d.tag == 0x0b)) then throw .unsupported
  if ¬ (∀ s ∈ ps, Attached b s) then throw .conflict
  return b

/-- Even a nested subprogram cannot contribute rows attributed to this physical function. -/
abbrev Anchored (pin : Info.Target) (xs : Rows) : Prop :=
  (∀ b ∈ xs.locals, b.owner.frames.getLast?.map Entity.die = some (Projection.identity pin)) ∧
  ∀ c ∈ xs.calls, c.owner.frames.getLast?.map Entity.die = some (Projection.identity pin)

/-- Build the entire slice before looking at a PC, name or expected observation.
An unprojectable candidate fails the entire query. -/
def collect (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (pin : Info.Target) : Result Rows := do
  let ds ← Graph.subtree cat p pin
  if pin.die.tag ≠ 0x2e then throw .unsupported
  Projection.defining pin
  let _ ← Projection.code tables pin
  let _ ← Projection.chain cat pin
  let locals ← (Graph.ids pin ds .definition).mapM (project cat p tables)
  let calls ← projectCalls cat p tables (Graph.ids pin ds .call)
  let rows := Rows.mk locals calls (Graph.ids pin ds .declaration)
  if ¬ ValidBindings locals then throw .invalid
  if ¬ Anchored pin rows then throw .unsupported
  return rows

/-- All and only explicit candidates under the physical root, once each and in
section order. No completeness assumption about a caller-supplied list of IDs. -/
structure Complete (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (pin : Info.Target) (rows : Rows) : Prop where
  graph : ∃ ds, Graph.Exact cat p pin ds
  functionTag : pin.die.tag = 0x2e
  defining : Projection.defining pin = .ok ()
  anchored : Anchored pin rows
  validLocals : ValidBindings rows.locals
  validCalls : ValidCalls rows.calls
  candidates : ∀ r, (rows.ids r).Pairwise (fun a b => a.offset < b.offset) ∧
    ∀ id, id ∈ rows.ids r ↔ Graph.Candidate pin r id
  objects : ∀ b ∈ rows.locals, Projection.Describes cat tables b.entity.die b ∧ Linked cat b
  sites : ∀ site ∈ rows.calls, Projection.DescribesCall cat tables site.die site

/-- Names and source identities may still be ambiguous within a complete slice. -/
def findLocal (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (pin : Info.Target) (pc : Nat) (key : Key) : Result Binding :=
  lookup ((collect cat p tables pin).map Rows.locals) pc key

end Silmaril.Dwarf.Bindings.Slice
end
