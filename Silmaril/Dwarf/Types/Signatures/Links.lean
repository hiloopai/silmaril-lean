module

public import Silmaril.Dwarf.Info.Defs
public import Silmaril.Dwarf.Wire.Writer.Defs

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
  (recordTag d.tag || d.tag == 0x04) && !d.children &&
  d.attrs.all (fun a => [0x01, 0x03, 0x39, 0x3a, 0x3b, 0x3c, 0x69].contains a.name) &&
  match d.attribute 0x3c with
  | some a => [0x0c, 0x19].contains a.form && a.value == .unsigned 1
  | none => c.gccProxies && d.attrs.map Info.Attribute.name == [0x69]

/-- Tags, attributes, lengths and indices use Wire's checked unsigned LEB128 writer. -/
def code (n : Nat) : Result (List UInt8) :=
  (Wire.Writer.uleb n).mapError fun _ => .invalid "signature code overflow"

def terminated (bs : List UInt8) : Result (List UInt8) :=
  (Wire.Writer.zbytes bs).mapError fun _ => .invalid "embedded zero"

/-- Emit enclosing record and namespace names outermost first. -/
def enclosing (c : Context) (t : Info.Target) : Nat → Result (List UInt8)
  | 0 => .error (.invalid "parent chain")
  | fuel + 1 => do
    let some pos := t.die.parent | throw (.missing "parent")
    if t.owner.root.pos == pos then return []
    let d ← Info.select "parent" t.owner.entries (·.pos == pos)
    unless recordTag d.tag || d.tag == 0x39 do throw (.unsupported "type context" d.tag)
    if (d.attribute 0x47).isSome then throw (.unsupported "context specification" d.pos)
    let parent : Info.Target := ⟨t.owner, d⟩
    let outer ← enclosing c parent fuel
    return outer ++ [0x43] ++ (← code d.tag) ++ (← terminated (← c.info.name parent))

/-- Compare names including their enclosing contexts when a declaration supplies a name. -/
def namesAgree (c : Context) (decl target : Info.Target) : Result Unit := do
  let some a := decl.die.attribute 0x03 | return ()
  let some b := target.die.attribute 0x03 | throw (.missing "definition name")
  let lhs ← c.info.string decl.owner a
  let rhs ← c.info.string target.owner b
  let left ← enclosing c decl decl.owner.entries.length
  let right ← enclosing c target target.owner.entries.length
  if lhs = rhs ∧ left = right then return ()
  else throw (.mismatch "declaration name")

/-- Present names denote the same octets in the two objects, with matching context bytes. -/
def NamesMatch (c : Context) (decl target : Info.Target) : Prop :=
  ∀ a, decl.die.attribute 0x03 = some a →
    ∃ b bs scope, target.die.attribute 0x03 = some b ∧
      Info.StringValue c.info decl.owner a bs ∧ Info.StringValue c.info target.owner b bs ∧
      enclosing c decl decl.owner.entries.length = .ok scope ∧
      enclosing c target target.owner.entries.length = .ok scope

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
      (compatible : Compatible c d t) (names : NamesMatch c d t) : Linked c src ref t

end Silmaril.Dwarf.Types.Signatures
