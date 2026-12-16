module

public import Silmaril.Dwarf.Bindings.Graph.Defs
public import Silmaril.Dwarf.Bindings.Constants.Defs

/-! # File-scope data objects and declarations, DWARF 4/5 §§2.13 and 4.1 -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Globals

/-- Direct compilation-unit children only. External linkage is not required. -/
abbrev FileObject (u : Info.DebugUnit) (d : Info.Die) : Prop :=
  d.parent = some u.root.pos ∧ (d.tag = 0x34 ∨ d.tag = 0x27)

structure Row where
  entity : Entity
  kind : DataKind
  name : Option String
  declaration : Bool
  deriving DecidableEq, Repr

def Row.id (b : Row) : DieId := b.entity.die

def Row.matches (b : Row) (declaration : Bool) (key : Key) : Bool :=
  b.declaration == declaration && match key with
    | .instanceId id => b.id == id
    | .source id => b.entity.source == id
    | .name n => !n.isEmpty && b.name == some n

/-- Only file-scope specifications can provide inherited properties. -/
abbrev Supported (s : Info.Target) : Prop :=
  FileObject s.owner s.die ∧ s.die.attribute 0x31 = none ∧
    s.die.attribute 0x2c = none ∧ s.die.attribute 0x46 = none

/-- Every linked object must itself have file scope. Storage and declaration
status belong solely to the concrete entry. -/
def project (cat : Info.Catalog) (tables : LocalTables) (t : Info.Target) : Result Row := do
  let ps ← Projection.chain cat t
  unless ∀ s ∈ t :: ps, Supported s do throw .unsupported
  unless ∀ s ∈ ps, Graph.Declared s.die do throw .conflict
  let name ← Projection.name tables ((Projection.provider t ps .name).getD t)
  let kind ← Projection.kind t.die.tag
  let obj := Entity.mk (Projection.identity t) (Projection.identity (Projection.terminal t ps))
  return ⟨obj, kind, name, decide (Graph.Declared t.die)⟩

def Describes (cat : Info.Catalog) (tables : LocalTables) (t : Info.Target) (b : Row) : Prop :=
  ∃ ps, Projection.Follows cat t ps ∧ ((t :: ps).map Projection.identity).Nodup ∧
    (∀ s ∈ t :: ps, Supported s) ∧ (∀ s ∈ ps, Graph.Declared s.die) ∧
    b.entity = ⟨Projection.identity t, Projection.identity (Projection.terminal t ps)⟩ ∧
    Projection.name tables ((Projection.provider t ps .name).getD t) = .ok b.name ∧
    Projection.kind t.die.tag = .ok b.kind ∧ (b.declaration = true ↔ Graph.Declared t.die)

def collect (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (pin : Info.Target) : Result (List Row) := do
  let ds ← Graph.subtree cat p pin
  if pin.die ≠ pin.owner.root then throw .unsupported
  let objects := ds.filter fun d => decide (FileObject pin.owner d)
  objects.mapM (fun d => project cat tables ⟨pin.owner, d⟩)

/-- All and only direct CU variable and constant children, including declarations. -/
structure Complete (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables)
    (pin : Info.Target) (rows : List Row) : Prop where
  graph : ∃ ds, Graph.Exact cat p pin ds
  root : pin.die = pin.owner.root
  order : (rows.map Row.id).Pairwise (fun a b => a.offset < b.offset)
  candidates : ∀ id, id ∈ rows.map Row.id ↔
    ∃ d ∈ pin.owner.entries, FileObject pin.owner d ∧ Graph.idAt pin d = id
  objects : ∀ b ∈ rows, ∃ d ∈ pin.owner.entries, Describes cat tables ⟨pin.owner, d⟩ b

/-- Explicitly choose declarations or definitions. A matching name never joins the two. -/
def find (rows : Result (List Row)) (declaration : Bool) (key : Key) : Result Row :=
  select rows List.Nodup (fun b => b.matches declaration key = true)

structure Event where
  pc : Nat
  entity : Entity
  kind : DataKind
  expected : Location.Expected

/-- The address domain is only a bound on the query PC, not a lifetime assertion. -/
def domain (m : Location.Machine) : List Location.Span := [⟨0, m.size.modulus⟩]

def storage (src : SectionInputs) (mode : Constant.Mode) (bits : Nat)
    (t : Info.Target) (a : Info.Attribute) : Result Location.Locations :=
  if a.name = 0x1c then
    if bits % 8 ≠ 0 then .error .unsupported
    else Constant.storage ⟨bits / 8, mode⟩ t a
  else src.storage t a

/-- Compare the complete value and its layout against the IR or linker map.
No implicit definition search or location inheritance for declaration overrides. -/
def validate (cat : Info.Catalog) (p : Info.Profile) (src : SectionInputs)
    (pin : Info.Target) (key : Key) (mode : Constant.Mode) (m : Location.Machine)
    (truth : Result Event) : Except CheckError Unit := do
  let b ← (find (collect cat p src.tables pin) false key).mapError CheckError.binding
  let e ← truth.mapError CheckError.binding
  unless pin.owner.header.addressSize = m.size.bytes do throw (.binding .conflict)
  unless e.pc = m.pc ∧ e.entity = b.entity ∧ e.kind = b.kind do throw (.binding .mismatch)
  if e.expected.layout.isNone then throw (.binding .incomplete)
  let ls ← (concreteStorage cat (storage src mode e.expected.bits) b.id).mapError CheckError.binding
  let ok ← (Location.verifyAtPC (domain m) ls m none e.expected).mapError CheckError.machine
  if ok then return () else throw (.binding (comparisonProblem ls m.pc))

def Correct (cat : Info.Catalog) (p : Info.Profile) (src : SectionInputs)
    (pin : Info.Target) (key : Key) (mode : Constant.Mode) (m : Location.Machine)
    (truth : Result Event) : Prop :=
  ∃ rows b e ls, Complete cat p src.tables pin rows ∧
    Unique rows (fun r => r.matches false key = true) b ∧ b.declaration = false ∧
    truth = .ok e ∧ pin.owner.header.addressSize = m.size.bytes ∧
    e.pc = m.pc ∧ e.entity = b.entity ∧ e.kind = b.kind ∧ e.expected.layout.isSome ∧
    concreteStorage cat (storage src mode e.expected.bits) b.id = .ok ls ∧
    Location.AtPCTrue (domain m) ls m none e.expected

end Silmaril.Dwarf.Bindings.Globals
end
