module

public import Silmaril.Dwarf.Info.Strings

/-! # Comparing subprogram descriptions with independent compiler facts -/

@[expose] public section
namespace Silmaril.Dwarf.Info

/-- Numeric comparison is appropriate for nonnegative sizes and encodings.
Negative signed constants, references and expressions are not sizes. -/
def Die.constant? (d : Die) (name : Nat) : Option Nat := do
  let a ← d.attribute name
  guard ((formClasses .v5 a.form).contains .constant)
  match a.value with
  | .unsigned n => some n
  | .signed n => if 0 ≤ n then some n.toNat else none
  | .octets _ => none

/-- The two scalar properties checked here. DW_ATE_signed is 5. -/
structure Scalar where
  byteSize : Nat
  encoding : Nat
  deriving DecidableEq, Repr

structure Signature where
  name : List UInt8
  result : Scalar
  parameters : List Scalar
  deriving DecidableEq, Repr

/-- Standard DW_ATE values from §7.8. Only compare nonempty storage. -/
def Scalar.known (s : Scalar) (v : Version) : Bool :=
  s.byteSize > 0 && 1 ≤ s.encoding && s.encoding ≤ (if v == .v4 then 0x10 else 0x12)

/-- Facts observed on the referenced base type. -/
def Scalar.Describes (s : Scalar) (d : Die) : Prop :=
  d.tag = 0x24 ∧ d.constant? 0x0b = some s.byteSize ∧ d.constant? 0x3e = some s.encoding

def HasScalar (cat : Catalog) (id : UnitId) (d : Die) (s : Scalar) : Prop :=
  ∃ a r t, d.attribute 0x49 = some a ∧ a.reference? = some r ∧
    Resolved cat id r t ∧ s.known t.owner.header.version ∧ s.Describes t.die

def Catalog.scalar (cat : Catalog) (id : UnitId) (d : Die) : Except Error Scalar := do
  let some a := d.attribute 0x49 | throw (.missing "DW_AT_type")
  let some r := a.reference? | throw (.invalid "DW_AT_type form")
  let t ← cat.resolve id r
  unless t.die.tag == 0x24 do throw (.unsupported "expected direct base type" t.die.tag)
  let some size := t.die.constant? 0x0b | throw (.missing "constant byte size")
  let some enc := t.die.constant? 0x3e | throw (.missing "constant encoding")
  let s : Scalar := ⟨size, enc⟩
  unless s.known t.owner.header.version do throw (.unsupported "scalar size or encoding" enc)
  return s

/-- Pair each direct formal parameter in declaration order with one independent
scalar description. Empty and missing type evidence are distinct. -/
inductive Parameters (cat : Catalog) (id : UnitId) : List Die → List Scalar → Prop
  | nil : Parameters cat id [] []
  | cons {d ds s ss} (head : HasScalar cat id d s) (tail : Parameters cat id ds ss) :
      Parameters cat id (d :: ds) (s :: ss)

def Target.children (f : Target) : List Die :=
  f.owner.entries.filter (·.parent == some f.die.pos)

def Target.parameters (f : Target) : List Die :=
  f.children.filter (·.tag == 0x05)

/-- A nonvariadic subprogram with explicit code attributes. This predicate
does not validate the addresses or require a particular range. -/
def Target.definition (f : Target) : Bool :=
  f.die.tag == 0x2e &&
    ((f.die.attribute 0x11).isSome || (f.die.attribute 0x55).isSome) &&
    (f.die.attribute 0x3c).isNone && (f.die.attribute 0x47).isNone &&
    !f.children.any (·.tag == 0x18)

/-- Accept a single unit-local origin link with no local override.
The target must carry its own signature attributes. -/
def originMatches (id : UnitId) (concrete abstractDie : Die) : Bool :=
  [0x03, 0x49].all (fun n => (concrete.attribute n).isNone) &&
    [0x31, 0x3c, 0x47].all (fun n => (abstractDie.attribute n).isNone) &&
    (concrete.attribute 0x47).isNone &&
    match (concrete.attribute 0x31).bind Attribute.reference? with
    | some (.unitRelative n) => id.start + n == abstractDie.pos
    | _ => false

/-- Concrete out-of-line instances may inherit a whole signature from a
single abstract instance in the same unit (§3.3.8). All parameters must
correspond in order. Partial overrides and multi-hop chains are excluded. -/
def OriginInstance (f src : Target) : Prop :=
  src.owner = f.owner ∧ src.die.tag = 0x2e ∧
    src.die.constant? 0x20 ∈ [some 1, some 2, some 3] ∧
    src.children.any (·.tag == 0x18) = false ∧
    originMatches f.owner.header.id f.die src.die ∧
    f.parameters.length = src.parameters.length ∧
    ∀ pair ∈ f.parameters.zip src.parameters, originMatches f.owner.header.id pair.1 pair.2

instance (f src) : Decidable (OriginInstance f src) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def SignatureSource (cat : Catalog) (f src : Target) : Prop :=
  (f.die.attribute 0x31 = none ∧ src = f) ∨
    ∃ a r, f.die.attribute 0x31 = some a ∧ a.reference? = some r ∧
      Resolved cat f.owner.header.id r src ∧ OriginInstance f src

def Catalog.signatureSource (cat : Catalog) (f : Target) : Except Error Target := do
  let some a := f.die.attribute 0x31 | return f
  let some r := a.reference? | throw (.invalid "abstract origin")
  let src ← cat.resolve f.owner.header.id r
  if OriginInstance f src then return src
  throw (.unsupported "abstract signature" f.die.pos)

def Context.name (ctx : Context) (f : Target) : Except Error (List UInt8) := do
  let some a := f.die.attribute 0x03 | throw (.missing "DW_AT_name")
  ctx.string f.owner a

/-- Find a unique named definition in one selected object. An
unreadable name on a candidate prevents a claim of uniqueness. -/
def Context.subprogram (ctx : Context) (obj : Nat) (name : List UInt8) :
    Except Error Target := do
  let mut candidates := []
  for u in ctx.catalog.units do
    if u.header.id.objectId == obj then
      for d in u.entries do
        let f : Target := ⟨u, d⟩
        if f.definition then
          let src ← ctx.catalog.signatureSource f
          if (← ctx.name src) == name then candidates := f :: candidates
  select "subprogram" candidates (fun _ => true)

/-- Truth relative to an independently supplied signature and explicit DIE
identity. This relation says nothing about code execution or calling convention. -/
def Agrees (ctx : Context) (id : UnitId) (displacement : Nat) (sig : Signature) : Prop :=
  ∃ f src, Resolved ctx.catalog id (.unitRelative displacement) f ∧ f.definition ∧
    SignatureSource ctx.catalog f src ∧
    (∃ a, src.die.attribute 0x03 = some a ∧ StringValue ctx src.owner a sig.name) ∧
    HasScalar ctx.catalog id src.die sig.result ∧
    Parameters ctx.catalog id src.parameters sig.parameters

def Context.observe (ctx : Context) (id : UnitId) (displacement : Nat) :
    Except Error Signature := do
  let f ← ctx.catalog.resolve id (.unitRelative displacement)
  unless f.definition do throw (.invalid "expected nonvariadic subprogram definition")
  let src ← ctx.catalog.signatureSource f
  let name ← ctx.name src
  let result ← ctx.catalog.scalar id src.die
  let params ← src.parameters.mapM (ctx.catalog.scalar id)
  return ⟨name, result, params⟩

/-- A mismatch means all requested properties were obtained and disagree.
Incomplete evidence preserves its original failure. -/
def Context.validateSignature (ctx : Context) (id : UnitId) (displacement : Nat)
    (expected : Signature) : Except Error Unit :=
  match ctx.observe id displacement with
  | .error err => .error err
  | .ok actual =>
    if actual = expected then .ok () else .error (.mismatch "subprogram signature")

end Silmaril.Dwarf.Info
