module

public import Silmaril.Dwarf.Info.Defs

/-! # Type-unit declaration links (DWARF 4 §5.5, DWARF 5 §5.7) -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Signatures

/-- Inputs for one consistently identified catalog. GNU signature-only proxies are opt-in. -/
structure Context where
  info : Info.Context
  profile : Info.Profile := .standard
  gccProxies : Bool := false

abbrev Result := Except Info.Error

/-- The tag must be the same on the declaration and the primary definition. -/
def recordTag (tag : Nat) : Bool := [0x02, 0x13, 0x17].contains tag

/-- Either an explicit declaration or GCC's bare signature attribute. -/
def declaration (c : Context) (d : Info.Die) : Bool :=
  recordTag d.tag && !d.children &&
  d.attrs.all (fun a => [0x01, 0x03, 0x39, 0x3a, 0x3b, 0x3c, 0x69].contains a.name) &&
  match d.attribute 0x3c with
  | some a => [0x0c, 0x19].contains a.form && a.value == .unsigned 1
  | none => c.gccProxies && d.attrs.map Info.Attribute.name == [0x69]

/-- A named declaration must identify a definition with exactly the same name bytes. -/
def namesAgree (c : Context) (decl target : Info.Target) : Result Unit := do
  if (decl.die.attribute 0x03).isSome then
    let name ← c.info.name decl
    if name != (← c.info.name target) then throw (.mismatch "declaration name")

/-- Conditions for a one-hop declaration link. Local layout overrides and chains are excluded. -/
def Compatible (c : Context) (decl target : Info.Target) : Prop :=
  declaration c decl.die ∧ decl.die.tag = target.die.tag ∧
  decl.owner.header.version = target.owner.header.version ∧
  target.die.attribute 0x69 = none ∧ target.die.attribute 0x3c = none ∧
  (target.die.constant? 0x0b).isSome
  deriving Decidable

/-- Follow at most one DW_AT_signature. The catalog owns all reference domains and uniqueness. -/
def Context.resolveType (c : Context) (src : Info.UnitId) (ref : Info.Reference) :
    Result Info.Target := do
  let d ← c.info.catalog.resolve src ref
  let some a := d.die.attribute 0x69 | return d
  let some (.signature sig) := a.reference? | throw (.invalid "DW_AT_signature form")
  let t ← c.info.catalog.resolve d.owner.header.id (.signature sig)
  unless Compatible c d t do throw (.invalid "type declaration")
  namesAgree c d t
  return t

/-- The precise links used to reach a type. This condition alone does not verify its hash. -/
inductive Linked (c : Context) (src : Info.UnitId) (ref : Info.Reference) : Info.Target → Prop
  | direct {t} (toType : Info.Resolved c.info.catalog src ref t)
      (plain : t.die.attribute 0x69 = none) : Linked c src ref t
  | declaration {d a sig t} (toDecl : Info.Resolved c.info.catalog src ref d)
      (attr : d.die.attribute 0x69 = some a) (form : a.reference? = some (.signature sig))
      (toType : Info.Resolved c.info.catalog d.owner.header.id (.signature sig) t)
      (compatible : Compatible c d t) (names : namesAgree c d t = .ok ()) : Linked c src ref t

end Silmaril.Dwarf.Types.Signatures
