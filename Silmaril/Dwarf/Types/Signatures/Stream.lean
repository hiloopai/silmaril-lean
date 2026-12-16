module

public import Silmaril.Dwarf.Types.Signatures.Links

/-! # Static type descriptions for DWARF 4 §7.27 and DWARF 5 §7.32 -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Signatures

/-- Supported scalar attributes in signature order. Type links follow these attributes. -/
def attributeOrder (v : Info.Version) : List Nat :=
  [0x03, 0x32, 0x33] ++ (if v == .v5 then [0x88] else []) ++ [0x34] ++
  (if v == .v4 then [0x0c] else []) ++
  [0x0d, 0x2e, 0x0b, 0x51, 0x6c, 0x1c, 0x1d, 0x37, 0x6b, 0x38, 0x3e] ++
  (if v == .v4 then [0x6d, 0x65] else [0x65, 0x6d]) ++
  [0x22, 0x61, 0x09, 0x27, 0x2f, 0x4c, 0x17, 0x49]

def indirectTag (tag : Nat) : Bool := [0x0f, 0x10, 0x1f, 0x42].contains tag

def typeTag (tag : Nat) : Bool :=
  recordTag tag || indirectTag tag ||
    [0x01, 0x04, 0x15, 0x16, 0x21, 0x24, 0x26, 0x35, 0x37].contains tag

/-- All input codes are small. Back-reference indices and block lengths are checked separately. -/
def code (n : Nat) : List UInt8 := (Wire.unsignedDigits 9 n).bytes

def signed (n : Int) : Result (List UInt8) :=
  if -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 then .ok (0x0d :: (Wire.signedDigits 9 n).bytes)
  else .error (.invalid "signature integer overflow")

/-- Canonical form and payload, independent of the abbreviation's form. -/
def scalar (c : Context) (t : Info.Target) (a : Info.Attribute) : Result (List UInt8) := do
  match Info.attributeClass c.profile t.owner.header.version a.name a.form, a.value with
  | some .string, _ => return [0x08] ++ (← c.info.string t.owner a) ++ [0]
  | some .constant, .unsigned n => signed n
  | some .constant, .signed n => signed n
  | some .flag, .unsigned n => return [0x0c, if n == 0 then 0 else 1]
  | some .block, .octets bs =>
    if bs.length ≥ 2 ^ 64 then throw (.invalid "signature block overflow")
    return [0x09] ++ code bs.length ++ bs
  | _, _ => throw (.unsupported "signature form" a.form)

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
    return outer ++ [0x43] ++ code d.tag ++ (← c.info.name parent) ++ [0]

/-- Only recursive reference expansion adds a type to the visited list. -/
inductive Part where
  | literal (bytes : List UInt8)
  | entry (t : Info.Target) (withContext : Bool)
  | reference (attr : Nat) (t : Info.Target)

def fieldPart (c : Context) (t : Info.Target) (a : Info.Attribute) : Result Part := do
  if a.name == 0x49 || a.name == 0x1d then
    let some ref := a.reference? | throw (.invalid "signature type reference")
    let target ← c.resolveType t.owner.header.id ref
    unless typeTag target.die.tag && target.owner.header.version == t.owner.header.version do
      throw (.unsupported "referenced type" target.die.tag)
    if (target.die.attribute 0x47).isSome then throw (.unsupported "specification" 0x47)
    if a.name == 0x49 && indirectTag t.die.tag && (target.die.attribute 0x03).isSome then
      let scope ← enclosing c target target.owner.entries.length
      return .literal ([0x4e] ++ code a.name ++ scope ++ [0x45] ++ (← c.info.name target) ++ [0])
    return .reference a.name target
  return .literal ([0x41] ++ code a.name ++ (← scalar c t a))

def child (c : Context) (parent : Info.Target) (d : Info.Die) : Result Part := do
  let t : Info.Target := ⟨parent.owner, d⟩
  if recordTag parent.die.tag && (typeTag d.tag || d.tag == 0x2e) &&
      (d.attribute 0x03).isSome then
    return .literal ([0x53] ++ code d.tag ++ (← c.info.name t) ++ [0])
  return .entry t false

/-- Expand one entry in canonical order, preserving child order and emitting a final zero.
Unknown attributes on expanded entries fail, except the listed non-semantic metadata. -/
def describe (c : Context) (t : Info.Target) (withContext : Bool) : Result (List Part) := do
  let d := t.die
  unless typeTag d.tag || (!withContext && [0x05, 0x0d, 0x18, 0x28].contains d.tag) do
    throw (.unsupported "signature tag" d.tag)
  let order := attributeOrder t.owner.header.version
  for a in d.attrs do
    unless order.contains a.name || [0x01, 0x39, 0x3a, 0x3b, 0x5a].contains a.name do
      throw (.unsupported "signature attribute" a.name)
  let scope ← if withContext then enclosing c t t.owner.entries.length else pure []
  let attrs ← (order.filterMap d.attribute).mapM (fieldPart c t)
  let children ← t.children.mapM (child c t)
  return [.literal (scope ++ [0x44] ++ code d.tag)] ++ attrs ++ children ++ [.literal [0]]

/-- Bounded traversal. The first visit to a referenced type precedes its recursive description. -/
def emit (c : Context) : Nat → List Info.Target → List Part → Result (List UInt8)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error (.invalid "signature traversal limit")
  | k + 1, vs, .literal bs :: rest => do return bs ++ (← emit c k vs rest)
  | k + 1, vs, .entry t top :: rest => do
    emit c k vs ((← describe c t top) ++ rest)
  | k + 1, vs, .reference a t :: rest => do
    if t ∈ vs then
      let i := vs.idxOf t + 1
      if i ≥ 2 ^ 64 then throw (.invalid "signature index overflow")
      return [0x52] ++ code a ++ code i ++ (← emit c k vs rest)
    else
      return [0x54] ++ code a ++ (← emit c k (vs ++ [t]) (.entry t true :: rest))

/-- Unbounded grammar for expansion. A repeated reference must designate the indexed type. -/
inductive Derives (c : Context) : List Info.Target → List Part → List UInt8 → Prop
  | done {vs} : Derives c vs [] []
  | literal {vs rest bytes bs} (tail : Derives c vs rest bytes) :
      Derives c vs (.literal bs :: rest) (bs ++ bytes)
  | entry {vs t top parts rest bytes} (expansion : describe c t top = .ok parts)
      (tail : Derives c vs (parts ++ rest) bytes) :
      Derives c vs (.entry t top :: rest) bytes
  | repeated {vs : List Info.Target} {i : Nat} {t a rest bytes} (hit : vs[i]? = some t)
      (fits : i + 1 < 2 ^ 64)
      (tail : Derives c vs rest bytes) :
      Derives c vs (.reference a t :: rest) ([0x52] ++ code a ++ code (i + 1) ++ bytes)
  | fresh {vs t a rest bytes} (newType : t ∉ vs)
      (tail : Derives c (vs ++ [t]) (.entry t true :: rest) bytes) :
      Derives c vs (.reference a t :: rest) ([0x54] ++ code a ++ bytes)

end Silmaril.Dwarf.Types.Signatures
