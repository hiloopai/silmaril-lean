module

public import Silmaril.Dwarf.Bindings.Local.Defs
public import Silmaril.Dwarf.Info.Defs

/-! # Local definitions and concrete ancestors in checked DWARF 4/5 units -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings

/-- Supplemental tables for a checked catalog. Unsupported lookups fail by default. -/
structure LocalTables where
  address : Info.Target → Info.Attribute → Result Nat := fun _ _ => .error .unsupported
  string : Info.Target → Info.Attribute → Result String := fun _ _ => .error .unsupported
  ranges : Info.Target → Info.Attribute → Result Ranges := fun _ _ => .error .unsupported

namespace Projection

def problem : Info.Error → Problem
  | .wire _ | .invalid _ => .invalid
  | .unsupported .. => .unsupported
  | .missing _ => .unavailable
  | .ambiguous _ => .ambiguous
  | .mismatch _ => .mismatch

def identity (t : Info.Target) : DieId :=
  ⟨t.owner.header.id.objectId, t.die.pos⟩

def target (cat : Info.Catalog) (id : DieId) : Result Info.Target :=
  (cat.lookup (.info id.object id.offset)).mapError problem

/-- Only simple, single-hop origin and specification links are in this profile. -/
def link (d : Info.Die) : Result (Option Info.Reference) :=
  match d.attribute 0x31, d.attribute 0x47 with
  | none, none => .ok none
  | some a, none | none, some a =>
    match a.reference? with
    | some r => .ok (some r)
    | none => .error .invalid
  | _, _ => .error .unsupported

/-- Inlined-subroutine roots refer to subprograms. Other supported origin pairs match tags. -/
def sourceTag (d : Info.Die) : Nat := if d.tag = 0x1d then 0x2e else d.tag

def source (cat : Info.Catalog) (t : Info.Target) : Result Info.Target := do
  if t.die.tag = 0x1d ∧ (t.die.attribute 0x31).isNone then throw .invalid
  let some r ← link t.die | return t
  let s ← (cat.resolve t.owner.header.id r).mapError problem
  if s.owner.header.id.space ≠ .info then throw .unsupported
  if identity t = identity s ∨ s.die.tag ≠ sourceTag t.die then throw .invalid
  if (← link s.die).isSome then throw .unsupported
  return s

def number (a : Info.Attribute) : Result Nat :=
  match a.value with
  | .unsigned n => .ok n
  | .signed n => if n < 0 then .error .invalid else .ok n.toNat
  | .octets _ => .error .unsupported

def address (tables : LocalTables) (t : Info.Target) (a : Info.Attribute) : Result Nat :=
  if a.form = 1 then number a else tables.address t a

/-- DW_AT_high_pc has address or constant class (§2.17.2). Never wrap a displacement. -/
def high (tables : LocalTables) (t : Info.Target) (lo : Nat) (a : Info.Attribute) : Result Nat :=
  match Info.attributeClass .standard t.owner.header.version 0x12 a.form with
  | some .address => address tables t a
  | some .constant => (number a).map (lo + ·)
  | _ => .error .invalid

def intervals (tables : LocalTables) (t : Info.Target) : Result Ranges := do
  match t.die.attribute 0x55, t.die.attribute 0x12 with
  | some a, none => tables.ranges t a
  | none, some upper => do
    let some lower := t.die.attribute 0x11 | throw .invalid
    let lo ← address tables t lower
    return [⟨lo, ← high tables t lo upper⟩]
  | none, none => throw .unavailable
  | _, _ => throw .invalid

def code (tables : LocalTables) (t : Info.Target) : Result Ranges := do
  let rs ← intervals tables t
  let limit := 256 ^ t.owner.header.addressSize
  if rs.Valid ∧ ∀ s ∈ rs, s.lo < limit ∧ s.hi ≤ limit then return rs
  else throw .invalid

/-- Follow a concrete parent in the same contribution. -/
def parent (cat : Info.Catalog) (t : Info.Target) : Result Info.Target := do
  let some pos := t.die.parent | throw .unsupported
  let p ← target cat ⟨t.owner.header.id.objectId, pos⟩
  if p.owner.header.id = t.owner.header.id ∧ pos < t.die.pos then return p
  else throw .invalid

/-- DW_AT_declaration is local to a DIE. Never inherit it from a specification. -/
def defining (t : Info.Target) : Result Unit := do
  let some decl := t.die.attribute 0x3c | return ()
  if (← number decl) = 0 then return () else throw .unsupported

/-- Walk concrete parents up to the physical subprogram. -/
def owner (cat : Info.Catalog) (tables : LocalTables) : Nat → Info.Target → Result Scope
  | 0, _ => .error .incomplete
  | fuel + 1, child => do
    let t ← parent cat child
    let _ ← defining t
    let rs ← code tables t
    let s ← source cat t
    let fn := Entity.mk (identity t) (identity s)
    match t.die.tag with
    | 0x2e => return .subprogram fn rs
    | 0x0b => return .lexical (← owner cat tables fuel t) fn.die rs
    | 0x1d => return .inlined (← owner cat tables fuel t) fn rs
    | _ => throw .unsupported

def name (tables : LocalTables) (t : Info.Target) : Result (Option String) := do
  let some a := t.die.attribute 3 | return none
  let n ← match a.value with
    | .octets bs =>
      match String.fromUTF8? ⟨bs.toArray⟩ with
      | some text => pure text
      | none => throw .unsupported
    | _ => tables.string t a
  return if n.isEmpty then none else some n

def start (tables : LocalTables) (t : Info.Target) : Result StartScope := do
  let some a := t.die.attribute 0x2c | return .whole
  match Info.attributeClass .standard t.owner.header.version a.name a.form with
  | some .constant => return .skip (← number a)
  | some .rnglist => return .ranges (← tables.ranges t a)
  | _ => throw .invalid

def kind : Nat → Result DataKind
  | 0x34 => .ok .variable
  | 0x05 => .ok .parameter
  | 0x27 => .ok .constant
  | _ => .error .unsupported

/-- Project one concrete local, rejecting non-defining declarations. -/
def binding (cat : Info.Catalog) (tables : LocalTables) (id : DieId) : Result Binding := do
  let t ← target cat id
  let k ← kind t.die.tag
  let _ ← defining t
  let s ← source cat t
  if identity s ≠ id ∧ (s.die.attribute 0x2c).isSome then throw .unsupported
  let n ← name tables (if (t.die.attribute 3).isSome then t else s)
  let scope ← owner cat tables t.owner.entries.length t
  let b := Binding.mk ⟨id, identity s⟩ k n scope (← start tables t)
  if b.Valid then return b else throw .invalid

/-- Evidence for a concrete ancestor, independent of the walk's fuel. -/
structure Level (cat : Info.Catalog) (tables : LocalTables) (child t s : Info.Target)
    (rs : Ranges) : Prop where
  parentFound : parent cat child = .ok t
  concrete : defining t = .ok ()
  sourceFound : source cat t = .ok s
  intervals : code tables t = .ok rs

/-- A concrete path ending at a subprogram. Lexical blocks add no inline frame. -/
inductive OwnedBy (cat : Info.Catalog) (tables : LocalTables) : Info.Target → Scope → Prop
  | fn {child t s rs} : Level cat tables child t s rs → t.die.tag = 0x2e →
      OwnedBy cat tables child (.subprogram ⟨identity t, identity s⟩ rs)
  | block {child t s rs outer} : Level cat tables child t s rs → t.die.tag = 0x0b →
      OwnedBy cat tables t outer → OwnedBy cat tables child (.lexical outer (identity t) rs)
  | inlineFn {child t s rs outer} : Level cat tables child t s rs → t.die.tag = 0x1d →
      OwnedBy cat tables t outer →
      OwnedBy cat tables child (.inlined outer ⟨identity t, identity s⟩ rs)

/-- Concrete membership, checked origin, projected attributes and lexical ancestry. -/
def Describes (cat : Info.Catalog) (tables : LocalTables) (id : DieId) (b : Binding) : Prop :=
  ∃ t s, Info.AtDestination cat (.info id.object id.offset) t ∧
    identity t = id ∧ defining t = .ok () ∧
    kind t.die.tag = .ok b.kind ∧ source cat t = .ok s ∧ b.entity = ⟨id, identity s⟩ ∧
    name tables (if (t.die.attribute 3).isSome then t else s) = .ok b.name ∧
    start tables t = .ok b.start ∧ OwnedBy cat tables t b.owner ∧ b.Valid

end Projection

/-- Project a concrete DIE selected by the compiler. Check catalog structure before
any attribute lookup. Missing or unsupported candidates are never silently dropped. -/
def projectLocal (cat : Info.Catalog) (profile : Info.Profile) (tables : LocalTables)
    (id : DieId) : Result Binding :=
  if cat.units.all (Info.DebugUnit.check profile) then Projection.binding cat tables id
  else .error .invalid

/-- Interpret only the selected concrete location or constant, with its owning unit.
The supplied decoder resolves list entries and lowers expressions or constants.
An absent concrete attribute never guesses a storage location. -/
def concreteStorage (cat : Info.Catalog)
    (decode : Info.Target → Info.Attribute → Result Location.Locations)
    (id : DieId) : Result Location.Locations := do
  let t ← Projection.target cat id
  match t.die.attribute 2, t.die.attribute 0x1c with
  | some a, none | none, some a => decode t a
  | none, none => throw .unavailable
  | some _, some _ => throw .invalid

/-- Select one concrete local by DIE, then validate its identity and every live copy. -/
def validateDie (cat : Info.Catalog) (profile : Info.Profile) (tables : LocalTables)
    (decode : Info.Target → Info.Attribute → Result Location.Locations) (id : DieId)
    (m : Location.Machine) (fb : Option Nat) (truth : Result (Observation Location.Expected)) :
    Except CheckError Unit := do
  let t ← (Projection.target cat id).mapError CheckError.binding
  if t.owner.header.addressSize ≠ m.size.bytes then throw (.binding .invalid)
  let b ← (projectLocal cat profile tables id).mapError CheckError.binding
  validateLocal (.ok [b]) (.instanceId id) (concreteStorage cat decode) m fb truth

namespace Projection

/-- Referenced subprograms and pointer objects have different meanings (§3.4.1). -/
def originKind (t : Info.Target) : Result CallOrigin :=
  match t.die.tag with
  | 0x2e => .ok (.direct (identity t))
  | 0x34 | 0x05 | 0x0d => .ok (.indirect (identity t))
  | _ => .error .invalid

/-- DW_AT_call_origin has reference class (DWARF 5 Table 7.5 erratum). -/
def callOrigin (cat : Info.Catalog) (t : Info.Target) : Result CallOrigin :=
  if (t.die.attribute 0x83).isSome ∨ (t.die.attribute 0x84).isSome then .error .unsupported
  else do
    let some a := t.die.attribute 0x7f | return .missing
    let some r := a.reference? | throw .invalid
    let s ← (cat.resolve t.owner.header.id r).mapError problem
    if s.owner.header.id.space ≠ .info then throw .unsupported
    originKind s

def callAddress (tables : LocalTables) (t : Info.Target) (attr : Nat) : Result (Option Nat) := do
  let some a := t.die.attribute attr | return none
  let pc ← address tables t a
  if pc < 256 ^ t.owner.header.addressSize then return some pc else throw .invalid

def isTail (t : Info.Target) : Result Bool := do
  let some a := t.die.attribute 0x82 | return false
  return (← number a) != 0

/-- A v5 call-site record may describe a transfer even without a return address. -/
def call (cat : Info.Catalog) (tables : LocalTables) (id : DieId) : Result CallSite := do
  let t ← target cat id
  if t.owner.header.version ≠ .v5 ∨ t.die.tag ≠ 0x48 then throw .unsupported
  let scope ← owner cat tables t.owner.entries.length t
  let callee ← callOrigin cat t
  let pc ← callAddress tables t 0x81
  let ret ← callAddress tables t 0x7d
  let tail ← isTail t
  let site := CallSite.mk id scope callee pc ret tail
  if site.Valid then return site else throw .invalid

def DescribesCall (cat : Info.Catalog) (tables : LocalTables) (id : DieId) (site : CallSite) :
    Prop :=
  ∃ t, Info.AtDestination cat (.info id.object id.offset) t ∧ identity t = id ∧
    site.die = id ∧ t.owner.header.version = .v5 ∧ t.die.tag = 0x48 ∧
    OwnedBy cat tables t site.owner ∧ callOrigin cat t = .ok site.origin ∧
    callAddress tables t 0x81 = .ok site.callPc ∧ callAddress tables t 0x7d = .ok site.returnPc ∧
    isTail t = .ok site.tailCall ∧ site.Valid

end Projection

/-- Check all supplied candidates before searching by the recorded instruction or return PC. -/
def projectCalls (cat : Info.Catalog) (profile : Info.Profile) (tables : LocalTables)
    (ids : List DieId) : Result (List CallSite) := do
  if !(cat.units.all (Info.DebugUnit.check profile)) then throw .invalid
  let rows ← ids.mapM (Projection.call cat tables)
  if ValidCalls rows then return rows else throw .invalid

/-- Select the DIE actually carrying the attributes. No inheritance is implicit. -/
def Anchor.die : Anchor → DieId
  | .declaration id | .call id => id

namespace Projection

def optionalNumber (t : Info.Target) (attr : Nat) : Result (Option Nat) :=
  match t.die.attribute attr with
  | none => .ok none
  | some a => (number a).map some

/-- DW_AT_decl_column/file/line and DW_AT_call_column/file/line (§2.14). -/
def coordinateBase (t : Info.Target) (anchor : Anchor) : Result Nat := do
  if identity t ≠ anchor.die then throw .invalid
  match anchor with
    | .declaration _ => pure 0x39
    | .call _ =>
      if t.die.tag = 0x1d ∨ (t.owner.header.version = .v5 ∧ t.die.tag = 0x48)
      then pure 0x57 else throw .unsupported

def coordinates (t : Info.Target) (anchor : Anchor) : Result Coordinates := do
  let first ← coordinateBase t anchor
  let column ← optionalNumber t first
  let file ← optionalNumber t (first + 1)
  let line ← optionalNumber t (first + 2)
  return ⟨anchor, file, line.getD 0, column.getD 0⟩

end Projection

/-- Compare coordinates in the file table of the unit that owns the selected DIE. -/
def validatePoint {α : Type} [DecidableEq α] (cat : Info.Catalog) (profile : Info.Profile)
    (anchor : Anchor) (policy : FilePolicy) (files : Info.UnitId → Nat → Result α)
    (withColumn : Bool) (truth : Result (SourcePoint α)) : Result Unit := do
  let t ← Projection.target cat anchor.die
  if !(t.owner.check profile) then throw .invalid
  if policy = .dwarf5Primary ∧ t.owner.header.version ≠ .v5 then throw .unsupported
  let c ← Projection.coordinates t anchor
  compareWith (c.resolve policy (files t.owner.header.id) withColumn) truth

end Silmaril.Dwarf.Bindings
end
