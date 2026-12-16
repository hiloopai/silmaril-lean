module

public import Silmaril.Dwarf.Names.Index.Defs
public import Silmaril.Dwarf.Types.Signatures.Defs

/-! # Name-index unit lists and split-object identity (DWARF 5 §6.1.1.2) -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Links
open Index Info

abbrev Result := Except Info.Error
abbrev Context := Types.Signatures.Context

/-- Select a header by its entire identity before testing its kind. -/
def UniqueUnit (cat : Catalog) (u : DebugUnit) : Prop :=
  cat.units.filter (·.header.id == u.header.id) = [u]
  deriving Decidable

/-- A CU locator must identify a unique skeleton and full CU with a common DWO ID. -/
def Split (cat : Catalog) (obj start : Nat) (u : DebugUnit) : Prop :=
  match u.header.kind with
  | .splitCompile id =>
    u.header.id.space = .dwo ∧ u.header.id.objectId ≠ obj ∧ UniqueUnit cat u ∧
    cat.units.filter (·.header.kind == .splitCompile id) = [u] ∧
    ∃ sk ∈ cat.units, sk.header.id = ⟨obj, .info, start⟩ ∧ UniqueUnit cat sk ∧
      cat.units.filter (·.header.kind == .skeleton id) = [sk]
  | _ => False

instance (cat obj start u) : Decidable (Split cat obj start u) := by
  unfold Split
  split <;> infer_instance

/-- A foreign TU is never selected by a local offset. With a locator,
search only the paired split object. Without one require a unique match
across *all* split objects supplied by the caller. -/
def Refers (cat : Catalog) (obj : Nat) (r : UnitRef) (u : DebugUnit) : Prop :=
  match r with
  | .cu start =>
    (u.header.id = ⟨obj, .info, start⟩ ∧ u.header.kind = .compile) ∨ Split cat obj start u
  | .tu start =>
    u.header.id = ⟨obj, .info, start⟩ ∧ u.header.kind.primary.isSome
  | .foreign sig hint =>
    u.header.id.space = .dwo ∧ u.header.id.objectId ≠ obj ∧
    u.header.kind.primary.map Prod.fst = some sig ∧
    ∀ start ∈ hint.toList, ∃ cu ∈ cat.units,
      Split cat obj start cu ∧ cu.header.id.objectId = u.header.id.objectId

instance (cat obj r u) : Decidable (Refers cat obj r u) := by
  unfold Refers
  split <;> infer_instance

def Identifies (cat : Catalog) (obj : Nat) (r : UnitRef) (u : DebugUnit) : Prop :=
  Selected cat.units (fun v => decide (Refers cat obj r v)) u ∧ UniqueUnit cat u

def owner (cat : Catalog) (obj : Nat) (r : UnitRef) : Result DebugUnit := do
  let u ← select "indexed unit" cat.units (fun v => decide (Refers cat obj r v))
  if UniqueUnit cat u then return u
  throw (.ambiguous "indexed unit ID")

/-- DIE offsets are relative to the selected full CU or TU. A TU
signature locates the unit, not necessarily the indexed DIE. -/
def AtDie (cat : Catalog) (obj : Nat) (r : UnitRef) (off : Nat) (t : Target) : Prop :=
  Identifies cat obj r t.owner ∧
    Selected t.owner.entries (·.pos == t.owner.header.id.start + off) t.die

def target (cat : Catalog) (obj : Nat) (r : UnitRef) (off : Nat) : Result Target := do
  let u ← owner cat obj r
  let d ← select "indexed DIE" u.entries (·.pos == u.header.id.start + off)
  return ⟨u, d⟩

/-- Recompute a CU type hash from the DIE graph. A TU signature
has a different purpose and cannot discharge this check. -/
def HashMatches (c : Context) (t : Target) (hash : Nat) : Prop :=
  t.owner.header.kind.primary = none ∧ ∃ bs,
    Types.Signatures.Derives c [t] [.entry t true] bs ∧ hash < 2 ^ 64 ∧
    Wire.encode c.info.endian 8 hash = (Types.Signatures.MD5.digest bs).drop 8

def checkHash (c : Context) (t : Target) (hash fuel : Nat) : Result Unit := do
  unless t.owner.header.kind.primary = none do throw (.invalid "type hash inside TU")
  let h ← c.compute t fuel
  if h = hash then return ()
  throw (.mismatch "index type hash")

end Silmaril.Dwarf.Names.Links
