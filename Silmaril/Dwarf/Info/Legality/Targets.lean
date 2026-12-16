module

public import Silmaril.Dwarf.Info.Legality.Sibling

/-! # Direct reference roles and type-unit primaries (DWARF 4/5 §§2, 3, 5, 7.5) -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Legality

/-- Supported direct type descriptions, including modifiers and typedefs.
A thrown-type entry describes a subprogram's exception list, and a
generic subrange describes dimensions. Neither is a direct type here. -/
def typeTags (v : Version) : List Nat :=
  [0x01, 0x02, 0x04, 0x0f, 0x10, 0x12, 0x13, 0x15, 0x16, 0x17, 0x1f, 0x20, 0x21,
   0x24, 0x26, 0x29, 0x2d, 0x35, 0x37, 0x38, 0x3b, 0x40, 0x42, 0x43] ++
  if v = .v5 then [0x44, 0x46, 0x47, 0x4b] else []

/-- Target roles in this opt-in policy. Offset comparisons include
the owning unit identity. Other reference attributes get resolution only. -/
def Role (u : DebugUnit) (d : Die) (a : Attribute) (t : Target) : Prop :=
  (a.name = 0x49 → t.die.tag ∈ typeTags t.owner.header.version ∧
    (u.header.id, d.pos) ≠ (t.owner.header.id, t.die.pos)) ∧
  (a.name = 0x69 → a.form = 0x20 ∧ d.tag ∈ typeTags u.header.version ∧
    t.die.tag = d.tag ∧ t.die.tag ∈ typeTags t.owner.header.version) ∧
  (d.tag = 0x3d ∧ a.name = 0x18 → t.owner.header.id ≠ u.header.id ∧
    t.owner.header.kind ∈ [.compile, .partialUnit] ∧ t.die = t.owner.root)

instance (u d a t) : Decidable (Role u d a t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- An absent decoded reference is never evidence for a reference-only role. -/
def NeedsReference (u : DebugUnit) (a : Attribute) : Prop :=
  a.name ∈ [0x01, 0x18, 0x49, 0x69] ∨ .reference ∈ formClasses u.header.version a.form

instance (u a) : Decidable (NeedsReference u a) :=
  inferInstanceAs (Decidable (_ ∨ _))

def AttributeOK (cat : Catalog) (u : DebugUnit) (d : Die) (a : Attribute) : Prop :=
  match a.reference? with
  | none => ¬ NeedsReference u a
  | some r =>
    if a.name = 0x01 then ∃ x, Sibling u d r x
    else ∃ t, Resolved cat u.header.id r t ∧ Role u d a t

def checkAttribute (cat : Catalog) (u : DebugUnit) (d : Die) (a : Attribute) : Except Error Unit :=
  match a.reference? with
  | none => if NeedsReference u a then .error (.invalid "reference payload") else .ok ()
  | some r =>
    if a.name = 0x01 then (sibling u d r).map (fun _ => ())
    else match cat.resolve u.header.id r with
      | .error err => .error err
      | .ok t =>
        if Role u d a t then .ok ()
        else .error (.mismatch s!"reference role, attribute {a.name} at DIE {d.pos}")

/-- Check every type-unit primary, even if no signature reference uses it. -/
def Primary (u : DebugUnit) : Prop :=
  ∀ sig n, u.header.kind.primary = some (sig, n) →
    ∃ d, Selected u.entries (·.pos == u.header.id.start + n) d ∧
      d.tag ∈ typeTags u.header.version

def checkPrimary (u : DebugUnit) : Except Error Unit :=
  match u.header.kind.primary with
  | none => .ok ()
  | some (_, n) =>
    match select "primary type" u.entries (·.pos == u.header.id.start + n) with
    | .error err => .error err
    | .ok d =>
      if d.tag ∈ typeTags u.header.version then .ok () else .error (.mismatch "primary type tag")

/-- Imported units must designate a unit entry (DWARF 5 issue 181019.1). -/
def Required (d : Die) : Prop :=
  d.tag = 0x3d → ∃ a ∈ d.attrs, a.name = 0x18

instance (d) : Decidable (Required d) :=
  inferInstanceAs (Decidable (_ → _))

def EntryOK (cat : Catalog) (u : DebugUnit) (d : Die) : Prop :=
  Required d ∧ ∀ a ∈ d.attrs, AttributeOK cat u d a

def Legal (cat : Catalog) : Prop :=
  ∀ u ∈ cat.units, Primary u ∧ ∀ d ∈ u.entries, EntryOK cat u d

def checkEntry (cat : Catalog) (u : DebugUnit) (d : Die) : Except Error Unit :=
  if Required d then d.attrs.forM (checkAttribute cat u d) else .error (.missing "DW_AT_import")

def checkUnit (cat : Catalog) (u : DebugUnit) : Except Error Unit := do
  checkPrimary u
  u.entries.forM (checkEntry cat u)

/-- For an already traversed catalog. Structural and byte evidence must
come separately. Lookup errors, including ambiguity, are preserved. -/
def check (cat : Catalog) : Except Error Unit :=
  cat.units.forM (checkUnit cat)

end Silmaril.Dwarf.Info.Legality
