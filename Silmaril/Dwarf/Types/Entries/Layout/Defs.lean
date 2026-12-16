module

public import Silmaril.Dwarf.Types.Entries.Layout.Model

/-! # Static subobject layouts and independently supplied compiler facts -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Layout

/-- Use the common Info resolver for literal, offset, supplementary and indexed names. -/
def context (info : Info.Context) (targets : Array Info.Target) (origin : BitOrigin)
    (profile : Info.Profile := .standard) : Context :=
  { catalog := info.catalog, targets, origin, profile
    name? := fun d a => do
      let bs ← (info.string d.owner a).toOption
      String.fromUTF8? ⟨bs.toArray⟩ }

/-- Propose one ordinary member, bit field or nonvirtual base. -/
def slot? (c : Context) (t : Table) (parent : RecordKind) (bytes : Nat)
    (d : Info.Target) : Option Slot := do
  let id ← (c.type? d).join
  let target ← t.nodes[id]?
  let size ← target.shape.bytes
  let access ← access? parent d
  let natural := target.alignment.bytes
  if d.die.tag == 0x1c then
    guard (baseAttrs d && parent != .unionType && isBase target.shape)
    let off ← (constant? d 0x38).join
    return ⟨⟨none, id, 8 * off, 8 * size, false⟩, .base, access, some (.inferred natural)⟩
  else
    let attrs ← c.attributes? (without d [0x32, 0x88])
    let field ← attrs.normalize? (version d) c.origin bytes size
    if field.bitField then
      guard (d.die.attribute 0x88).isNone
      return ⟨field, .field, access, none⟩
    else
      return ⟨field, .field, access, some (← alignment? d natural)⟩

/-- Propose a fully sized node using only entries whose storage is already known. -/
def node? (c : Context) (t : Table) (d : Info.Target) : Option Node := do
  let (shape, slots) ← match recordKind? d.die.tag with
    | some k => do
      guard (recordAttrs d)
      let size ← (constant? d 0x0b).join
      let slots ← (children d).mapM (slot? c t k size)
      pure (Shape.record k size (slots.map Slot.member), slots)
    | none => do
      if d.die.tag == 1 then
        guard (permits d [0x49, 0x0b, 0x88])
        let [r] := children d | none
        let count ← (constant? r 0x37).join <|> ((constant? r 0x2f).join.map (· + 1))
        guard (Bounds c t r count)
        let elem ← (c.type? d).join
        let size ← t.graph.bytes elem
        pure (Shape.arrayType (count * size) count elem, [])
      else
        pure (← c.shape? t.graph (without d [0x88]), [])
  return ⟨shape, ← alignment? d (t.fallback shape slots), slots⟩

inductive Failure where
  | invalidUnit
  | unboundRoot
  | unsupported (index : Nat)
  | inconsistentLayout
  | graph (error : Error)
  | missingRequirements
  | wrongRequirements
  deriving Repr, DecidableEq

/-- Build candidates in dependency order, admitting pointer cycles. A failure
names the first unsupported DIE or unavailable storage dependency. -/
def propose (c : Context) : Except Failure Table :=
  c.targets.foldlM (init := ⟨#[]⟩) fun t d =>
    match node? c t d with
    | none => .error (.unsupported t.nodes.size)
    | some n => .ok ⟨t.nodes.push n⟩

/-- Extraction checks unit structure and the independent storage predicates.
The result alone is insufficient to establish ABI truth. -/
def extract (c : Context) : Except Failure Table :=
  if ¬∀ u ∈ c.catalog.units, u.check c.profile = true then .error .invalidUnit
  else match propose c with
  | .error e => .error e
  | .ok t => if t.Describes c then .ok t else .error .inconsistentLayout

def Table.Complies (t : Table) (c : Context) : Prop :=
  (∀ u ∈ c.catalog.units, u.WellFormed c.profile) ∧ t.Describes c

/-- Agreement covers both the original graph and every type and slot requirement. -/
def Table.Correct (t : Table) (root : Nat) (key : Nat → Nat) (ir : Compiler)
    (expected : Nat) : Prop :=
  t.graph.Correct root key ir.shapes expected ∧ t.Matches key ir

/-- Missing compiler facts fail even if the DIE explicitly declared alignment. -/
def Table.compare (t : Table) (root : Nat) (key : Nat → Nat) (ir : Compiler)
    (expected : Nat) : Except Failure Unit :=
  match t.graph.validate root key ir.shapes expected with
  | .error e => .error (.graph e)
  | .ok () =>
    if t.Matches key ir then .ok ()
    else if ∀ i : Fin t.nodes.size, (ir.requirements (key i.val)).isSome then
      .error .wrongRequirements
    else .error .missingRequirements

/-- Bind a root, extract its supplied closure, and compare with independent compiler facts. -/
def verify (c : Context) (src : Info.UnitId) (ref : Info.Reference)
    (key : Nat → Nat) (ir : Compiler) (expected : Nat) : Except Failure (Nat × Table) := do
  let some root := c.link? src ref | throw .unboundRoot
  let t ← extract c
  t.compare root key ir expected
  return (root, t)

end Silmaril.Dwarf.Types.Entries.Layout
