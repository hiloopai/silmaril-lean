module

public import Silmaril.Dwarf.Bindings.Defs
public import Silmaril.Dwarf.Info.Defs

/-! # Origin and specification chains (DWARF 4/5 §§2.13, 3.3.8) -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Projection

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

/-- A linear chain rejects competing origin and specification edges. -/
def link (d : Info.Die) : Result (Option Info.Reference) :=
  match d.attribute 0x31, d.attribute 0x47 with
  | none, none => .ok none
  | some a, none | none, some a =>
    match a.reference? with
    | some r => .ok (some r)
    | none => .error .invalid
  | _, _ => .error .ambiguous

/-- Inlined-subroutine roots refer to subprograms. Other supported origin pairs match tags. -/
def sourceTag (d : Info.Die) : Nat := if d.tag = 0x1d then 0x2e else d.tag

/-- Inline expansions need a concrete abstract-origin edge. -/
abbrev HasOrigin (t : Info.Target) : Prop :=
  t.die.tag = 0x1d → (t.die.attribute 0x31).isSome = true

/-- Resolve each edge in its own unit. Confirm uniqueness of the section identity
even for unit-relative references into a hand-assembled catalog. -/
def nextSource (cat : Info.Catalog) (t : Info.Target) (r : Info.Reference) : Result Info.Target := do
  let s ← (cat.resolve t.owner.header.id r).mapError problem
  if s.owner.header.id.space ≠ .info then throw .unsupported
  if s.die.tag ≠ sourceTag t.die then throw .invalid
  let _ ← target cat (identity s)
  return s

/-- Success records every edge, including the terminal absence of another link. -/
inductive Follows (cat : Info.Catalog) : Info.Target → List Info.Target → Prop
  | stop {t} : HasOrigin t → link t.die = .ok none → Follows cat t []
  | step {t s r rest} : HasOrigin t → link t.die = .ok (some r) →
      Info.Resolved cat t.owner.header.id r s → s.owner.header.id.space = .info →
      s.die.tag = sourceTag t.die → Follows cat s rest → Follows cat t (s :: rest)

/-- The visited identities include the object number. Detect cycles even if the
requested attribute is already present. Fuel exhaustion yields no partial path. -/
def walk (cat : Info.Catalog) : Nat → List DieId → Info.Target → Result (List Info.Target)
  | 0, _, _ => .error .incomplete
  | n + 1, seen, t =>
    if identity t ∈ seen ∨ ¬HasOrigin t then .error .invalid
    else do
      let some r ← link t.die | return []
      let s ← nextSource cat t r
      let rest ← walk cat n (identity t :: seen) s
      return s :: rest

/-- On checked catalogs the number of root and body events bounds the number of DIEs. -/
def chain (cat : Info.Catalog) (t : Info.Target) : Result (List Info.Target) :=
  walk cat (1 + (cat.units.map fun u => 1 + u.body.length).sum) [] t

def terminal (t : Info.Target) (ps : List Info.Target) : Info.Target := ps.getLastD t

def origin (cat : Info.Catalog) (t : Info.Target) : Result Info.Target :=
  (chain cat t).map (terminal t)

/-- Source properties that may be inherited in this profile. -/
inductive Property where
  | name | typeRef | declFile | declLine | declColumn
  deriving DecidableEq, Repr

def Property.code : Property → Nat
  | .name => 3
  | .typeRef => 0x49
  | .declFile => 0x3a
  | .declLine => 0x3b
  | .declColumn => 0x39

/-- Return the nearest provider with its original owning unit. -/
def provider (t : Info.Target) (ps : List Info.Target) (attr : Property) : Option Info.Target :=
  (t :: ps).find? fun s => (s.die.attribute attr.code).isSome

end Silmaril.Dwarf.Bindings.Projection
end
