module

public import Silmaril.Dwarf.Types.Entries.Closure.Model

/-! # Checked extraction from unordered roots -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Closure

open Info (Target)

/-- Diagnostic coordinates in the original catalog, before dense IDs exist. -/
structure Site where
  unitId : Info.UnitId
  pos : Nat
  tag : Nat
  deriving Repr, DecidableEq

def site (d : Target) : Site := ⟨d.owner.header.id, d.die.pos, d.die.tag⟩

inductive Issue where
  | invalidUnits | invalidRoots | storageCycle
  | badLink (atDie : Site)
  | badName (atDie : Site)
  | unsupported (atDie : Site)
  | incompleteStorage (atDie : Site)
  | inconsistent
  | wrongRoot | collapsedIdentity | missingCompiler | wrongShape | wrongFact
  deriving Repr, DecidableEq

/-- Require a type reference on a member or variable before requesting its storage. -/
def typeOf (cat : Info.Catalog) (source : Target) : Except Issue Target :=
  if source ∈ catalogEntries cat then
    match referent? cat source with
    | some d => .ok d
    | none => .error (.badLink (site source))
  else .error (.badLink (site source))

/-- Construct a complete record from storage children only. Reuse Layout for
versioned bit placement, inheritance, access and inferred alignment. -/
def record (c : Context) (t : Layout.Table) (d : Target) (k : RecordKind) :
    Except Issue Layout.Node := do
  let some b := (constant? d 0x0b).join | throw (.unsupported (site d))
  unless Layout.recordAttrs d do throw (.unsupported (site d))
  let slots ← (parts d).mapM fun x => do
    let some f := Layout.slot? c t k b x | throw (.unsupported (site x))
    pure f
  let shape := Shape.record k b (slots.map Layout.Slot.member)
  let some a := Layout.alignment? d (t.fallback shape slots) | throw (.unsupported (site d))
  return ⟨shape, a, slots⟩

def Storage.add (s : Storage) (c : Context) (d : Target) : Except Issue Storage := do
  for x in sources d do
    if (c.type? x).isNone then throw (.badLink (site x))
  if let some k := declaration? d then
    return { s with unsized := s.unsized.push (.declaration k) }
  if let some q := modifier? d.die.tag then
    let some i := (c.type? d).join | throw (.badLink (site d))
    if i ≥ s.sized.nodes.size then
      unless !d.die.children && permits d [0x49] do throw (.unsupported (site d))
      return { s with unsized := s.unsized.push (.modified q none i) }
  unless s.unsized.isEmpty do throw .inconsistent
  if d.die.tag != 0x0f then
    for x in sources d do
      if let some i := (c.type? x).join then
        if i ≥ s.sized.nodes.size then throw (.incompleteStorage (site x))
  let n ← match Layout.recordKind? d.die.tag with
    | some k => record c s.sized d k
    | none => match Layout.node? c s.sized d with
      | none => .error (.unsupported (site d))
      | some n => .ok n
  return { s with sized := ⟨s.sized.nodes.push n⟩ }

def build (c : Context) : Except Issue Table := do
  let mut labels := #[]
  let mut storage : Storage := {}
  for d in c.targets do
    let some name := label? c d | throw (.badName (site d))
    labels := labels.push name
    storage ← storage.add c d
  return ⟨c.targets, labels, storage⟩

/-- Supply actual root type DIEs in any order. Endianness for section reads
and bit numbering for member coordinates are separate target conventions. -/
def extract (info : Info.Context) (roots : List Target) (origin : BitOrigin)
    (profile : Info.Profile := .standard) : Except Issue Table :=
  let cat := info.catalog
  if ¬((cat.units.map (·.header.id)).Nodup ∧ ∀ u ∈ cat.units, u.check profile = true) then
    .error .invalidUnits
  else if ¬(roots ≠ [] ∧ ∀ d ∈ roots, d ∈ catalogEntries cat) then .error .invalidRoots
  else match plan cat roots with
  | none => .error .storageCycle
  | some ds =>
    let c := Layout.context info ds.toArray origin profile
    match build c with
    | .error e => .error e
    | .ok t => if t.Describes c then .ok t else .error .inconsistent

/-- Successful extraction is exact unbounded reachability plus checked
storage at the original entries. It makes no compiler claim. -/
def Table.Complies (t : Table) (info : Info.Context) (roots : List Target)
    (o : BitOrigin) (p : Info.Profile) : Prop :=
  roots ≠ [] ∧ (info.catalog.units.map (·.header.id)).Nodup ∧
  (∀ u ∈ info.catalog.units, u.WellFormed p) ∧
  (∀ d, d ∈ t.targets.toList ↔ Reach info.catalog roots d) ∧
  t.Describes (Layout.context info t.targets o p)

/-- Each root is paired with its independently expected compiler type ID. -/
abbrev Requests := List (Target × Nat)

def Table.Binds (t : Table) (requests : Requests) (key : Nat → Nat) : Prop :=
  requests ≠ [] ∧ ∀ r ∈ requests, (t.id? r.1).map key = some r.2
  deriving Decidable

/-- Check shape, nominal identities, requirements and root bindings. Use on
an extracted table, or use verify for the combined contract. -/
def Table.compare (t : Table) (requests : Requests) (key : Nat → Nat)
    (ir : Compiler) : Except Issue Unit :=
  if ¬ t.Binds requests key then .error .wrongRoot
  else if t.Agrees key ir then .ok ()
  else if ¬ ((List.range t.targets.size).map key).Nodup then .error .collapsedIdentity
  else if ¬ ∀ i : Fin t.targets.size,
      (ir.shapes (key i.val)).isSome ∧ (ir.facts (key i.val)).isSome then .error .missingCompiler
  else if ¬ t.graph.Agrees key ir.shapes then .error .wrongShape
  else .error .wrongFact

/-- The mapping proposal sees the assigned IDs. The expected roots and all
compiler facts are supplied separately. No order or size witness is needed. -/
def verify (info : Info.Context) (requests : Requests) (origin : BitOrigin)
    (key : Table → Nat → Nat) (ir : Compiler) (profile : Info.Profile := .standard) :
    Except Issue Table := do
  let t ← extract info (requests.map Prod.fst) origin profile
  t.compare requests (key t) ir
  return t

end Silmaril.Dwarf.Types.Entries.Closure
