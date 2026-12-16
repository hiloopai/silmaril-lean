module

/-!
# Resolved DWARF types

Static, eight-bit-byte profile of DWARF 5 chapter 5 and DWARF 4 chapter 5.
Indices identify resolved entries within one graph. See the
[Types guide](../../../docs/ssa/dwarf/types.md) for the normalization boundary.
-/

@[expose] public section
namespace Silmaril.Dwarf.Types

/-- Supported whole-object base encodings (§5.1). -/
inductive Encoding where
  | boolean | signed | unsigned | signedChar | unsignedChar | float | address
  deriving DecidableEq, Repr

inductive Modifier where
  | typedef | const | volatile | restrict
  deriving DecidableEq, Repr

inductive RecordKind where
  | structureType | unionType | classType
  deriving DecidableEq, Repr

/-- A half-open interval in target bit order, relative to the containing object. -/
structure Member where
  name : Option String
  typeId : Nat
  start : Nat
  width : Nat
  bitField : Bool := false
  deriving DecidableEq, Repr

def Member.stop (m : Member) : Nat := m.start + m.width

/-- Ordinary members occupy their complete type. A bit field may be narrower. -/
def Member.Fits (m : Member) (recordBytes typeBytes : Nat) : Prop :=
  0 < m.width ∧ m.stop ≤ 8 * recordBytes ∧
  if m.bitField then m.width ≤ 8 * typeBytes
  else m.start % 8 = 0 ∧ m.width = 8 * typeBytes
  deriving Decidable

/-- The order of the DIEs need not be the order in memory. -/
def Member.Separate (a b : Member) : Prop :=
  a.stop ≤ b.start ∨ b.stop ≤ a.start
  deriving Decidable

/-- Which end of a storage unit is first in the target's bit numbering convention? -/
inductive BitOrigin where
  | low | high
  deriving DecidableEq, Repr

/-- Constant DWARF 4 §5.5.6 legacy coordinates. Offset counts from the high end. -/
structure Legacy where
  byteOffset : Nat
  unitBytes : Nat
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Convert to a record-relative bit offset. Check the interval before subtracting. -/
def Legacy.start? (b : Legacy) (origin : BitOrigin) : Option Nat :=
  if 0 < b.width ∧ b.offset + b.width ≤ 8 * b.unitBytes then
    some (8 * b.byteOffset + match origin with
      | .low => 8 * b.unitBytes - (b.offset + b.width)
      | .high => b.offset)
  else none

/-- A position inside the unit leaving exactly the reported gap at its high end. -/
def Legacy.Placed (b : Legacy) (origin : BitOrigin) (start : Nat) : Prop :=
  0 < b.width ∧ 8 * b.byteOffset ≤ start ∧
  start + b.width ≤ 8 * (b.byteOffset + b.unitBytes) ∧
  match origin with
  | .low => start + b.width + b.offset = 8 * (b.byteOffset + b.unitBytes)
  | .high => start = 8 * b.byteOffset + b.offset

/-- Constants after form decoding and link resolution. Missing means absent.
Reject expressions, failed reads, negative values and duplicate attributes upstream. -/
structure MemberAttrs where
  name : Option String
  typeId : Nat
  dataMemberLocation : Option Nat := none
  dataBitOffset : Option Nat := none
  bitOffset : Option Nat := none
  byteSize : Option Nat := none
  bitSize : Option Nat := none
  deriving DecidableEq, Repr

/-- In the modern representation a byte location excludes a data bit offset.
Absence of both on an instance member means that it begins at the containing origin. -/
def MemberAttrs.Start (a : MemberAttrs) (start : Nat) : Prop :=
  match a.dataBitOffset with
  | some i => a.dataMemberLocation = none ∧ start = i
  | none => start = 8 * a.dataMemberLocation.getD 0

/-- Placement in either the modern representation or the DWARF 4 compatibility form. -/
def MemberAttrs.Places (a : MemberAttrs) (version : Nat) (origin : BitOrigin)
    (recordBytes typeBytes : Nat) (m : Member) : Prop :=
  (version = 4 ∨ version = 5) ∧ m.typeId = a.typeId ∧ m.name = a.name ∧
  m.Fits recordBytes typeBytes ∧
  match a.bitOffset with
  | none => a.Start m.start ∧
    match a.bitSize with
    | some n => a.byteSize = none ∧ m.bitField = true ∧ m.width = n
    | none => m.bitField = false ∧ m.width = 8 * a.byteSize.getD typeBytes
  | some gap =>
    version = 4 ∧ a.dataBitOffset = none ∧ a.bitSize = some m.width ∧ m.bitField = true ∧
    (Legacy.mk (a.dataMemberLocation.getD 0) (a.byteSize.getD typeBytes) gap m.width).Placed
      origin m.start

/-- Normalize constant instance-member attributes. Storage must fit the enclosing type. -/
def MemberAttrs.normalize? (a : MemberAttrs) (version : Nat) (origin : BitOrigin)
    (recordBytes typeBytes : Nat) : Option Member := do
  guard (version = 4 ∨ version = 5)
  let size := a.byteSize.getD typeBytes
  let width := a.bitSize.getD (8 * size)
  let loc := a.dataMemberLocation.getD 0
  let start ← match a.bitOffset with
    | some gap => do
      guard (version = 4 ∧ a.dataBitOffset = none ∧ a.bitSize.isSome)
      (Legacy.mk loc size gap width).start? origin
    | none => do
      guard (a.byteSize = none ∨ a.bitSize = none)
      guard (a.dataMemberLocation = none ∨ a.dataBitOffset = none)
      pure (a.dataBitOffset.getD (8 * loc))
  let m := Member.mk a.name a.typeId start width a.bitSize.isSome
  guard (m.Fits recordBytes typeBytes)
  return m

/-- Source-level prototype. Absence of a result here means known void. -/
structure Prototype where
  result : Option Nat
  params : List Nat
  variadic : Bool := false
  deriving DecidableEq, Repr

/-- An observation at one type ID. Sizes are in bytes, including padding.
A declaration is explicitly incomplete. A missing pointer target means known void. -/
inductive Shape where
  | base (encoding : Encoding) (bytes : Nat)
  | pointer (bytes : Nat) (target : Option Nat)
  | modified (kind : Modifier) (bytes : Option Nat) (target : Nat)
  | arrayType (bytes count element : Nat)
  | record (kind : RecordKind) (bytes : Nat) (members : List Member)
  | declaration (kind : RecordKind)
  | enumeration (bytes underlying : Nat) (values : List (String × Int))
  | subroutine (prototype : Prototype)
  deriving DecidableEq, Repr

/-- Unsized types may be referenced without providing storage. -/
def Shape.bytes : Shape → Option Nat
  | .base _ n | .pointer n _ | .arrayType n .. | .record _ n _ | .enumeration n .. => some n
  | .modified _ size _ => size
  | .declaration _ | .subroutine _ => none

/-- Edges that require the referenced layout before the enclosing layout. -/
def Shape.dependencies : Shape → List Nat
  | .modified _ _ t | .arrayType _ _ t | .enumeration _ t _ => [t]
  | .record _ _ ms => ms.map Member.typeId
  | _ => []

/-- All outgoing references, including indirect ones. Prototype results come first when present. -/
def Shape.refs : Shape → List Nat
  | .pointer _ t => t.toList
  | .subroutine p => p.result.toList ++ p.params
  | s => s.dependencies

/-- Change only the identity space, preserving member order and every layout observation. -/
def Shape.rename (key : Nat → Nat) : Shape → Shape
  | .pointer n t => .pointer n (t.map key)
  | .modified q n t => .modified q n (key t)
  | .arrayType n count t => .arrayType n count (key t)
  | .record k n ms => .record k n (ms.map fun m => { m with typeId := key m.typeId })
  | .enumeration n t vs => .enumeration n (key t) vs
  | .subroutine p => .subroutine { p with result := p.result.map key, params := p.params.map key }
  | s => s

/-- A dense table plus a certificate for by-value recursion. The default is dependency order. -/
structure Graph where
  types : Array Shape
  rank : Nat → Nat := id

/-- Relax dependency heights until stable or the supplied round limit is reached.
The result is only a proposed certificate. Validity checks each edge independently. -/
def Graph.heights (types : Array Shape) (previous : Array Nat) : Nat → Array Nat
  | 0 => previous
  | n + 1 =>
    let next := types.map fun s =>
      s.dependencies.foldl (fun h j => max h (previous.getD j 0 + 1)) 0
    if next == previous then previous else Graph.heights types next n

/-- Keep the producer's order and infer candidate ranks. Validate before using the graph. -/
def Graph.ofTypes (types : Array Shape) : Graph :=
  let ranks := heights types (Array.replicate types.size 0) types.size
  ⟨types, fun i => ranks.getD i 0⟩

def Graph.lookup (g : Graph) (i : Nat) : Option Shape := g.types[i]?

def Graph.bytes (g : Graph) (i : Nat) : Option Nat := (g.lookup i).bind Shape.bytes

/-- Require positive, known storage before using a member or array element by value. -/
def Graph.Stored (g : Graph) (i : Nat) (p : Nat → Prop) : Prop :=
  ∃ n ∈ (g.bytes i).toList, 0 < n ∧ p n

instance (g : Graph) (i : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (g.Stored i p) := by unfold Graph.Stored; infer_instance

/-- Local layout obligations in the static profile. Union arms share origin zero. -/
def Graph.Layout (g : Graph) : Shape → Prop
  | .base _ n | .pointer n _ => 0 < n
  | .modified _ size t => size = g.bytes t
  | .arrayType n count t => 0 < count ∧ g.Stored t (fun size => n = count * size)
  | .record kind n ms =>
    0 < n ∧ (∀ m ∈ ms, g.Stored m.typeId (m.Fits n)) ∧
      if kind = .unionType then ∀ m ∈ ms, m.start = 0 else ms.Pairwise Member.Separate
  | .enumeration n t _ => 0 < n ∧ g.bytes t = some n
  | .declaration _ | .subroutine _ => True

instance (g : Graph) (s : Shape) : Decidable (g.Layout s) := by
  cases s <;> unfold Graph.Layout <;> infer_instance

/-- Static consistency of every supplied entry. This alone makes no claim about emitted code. -/
def Graph.Valid (g : Graph) : Prop :=
  ∀ i : Fin g.types.size,
    (∀ j ∈ g.types[i.val].refs, j < g.types.size) ∧
    (∀ j ∈ g.types[i.val].dependencies, g.rank j < g.rank i.val) ∧
    g.Layout g.types[i.val]
  deriving Decidable

/-- Indices are local to the compiler's own type table. Missing facts are explicit. -/
abbrev ABI := Nat → Option Shape

/-- Check every debug entry against independently supplied compiler observations. -/
def Graph.Agrees (g : Graph) (key : Nat → Nat) (abi : ABI) : Prop :=
  ∀ i : Fin g.types.size, abi (key i.val) = some (g.types[i.val].rename key)
  deriving Decidable

/-- A rooted check rules out vacuous agreement and binds the root to an expected IR type. -/
def Graph.Correct (g : Graph) (root : Nat) (key : Nat → Nat) (abi : ABI)
    (expected : Nat) : Prop :=
  root < g.types.size ∧ key root = expected ∧ g.Valid ∧ g.Agrees key abi
  deriving Decidable

inductive Error where
  | missingRoot | wrongRoot | invalidGraph | missingABI | mismatch
  deriving DecidableEq, Repr

/-- Validate a resolved debug graph and its proposed correspondence to a compiler type table. -/
def Graph.validate (g : Graph) (root : Nat) (key : Nat → Nat) (abi : ABI)
    (expected : Nat) : Except Error Unit :=
  if root ≥ g.types.size then .error .missingRoot
  else if key root ≠ expected then .error .wrongRoot
  else if ¬g.Valid then .error .invalidGraph
  else if g.Agrees key abi then .ok ()
  else if ∀ i : Fin g.types.size, (abi (key i.val)).isSome then .error .mismatch
  else .error .missingABI

/-- Follow a finite sequence of edge indices. A missing entry or edge fails, even at the leaf. -/
def follow (table : Nat → Option Shape) (i : Nat) : List Nat → Option Nat
  | [] => (table i).map fun _ => i
  | edge :: rest => do
    let s ← table i
    let next ← s.refs[edge]?
    follow table next rest

/-- The dependency traversal relation, oriented child before parent. -/
def Graph.Depends (g : Graph) (child parent : Nat) : Prop :=
  ∃ s, g.lookup parent = some s ∧ child ∈ s.dependencies

/-- A member ordinal, zero-based array index, or explicit traversal of a modifier. -/
inductive Selector where
  | field (ordinal : Nat)
  | element (index : Nat)
  | unmodify
  deriving DecidableEq, Repr

/-- Bit range relative to the root object. A bit field is a terminal selection. -/
structure Span where
  typeId : Nat
  start : Nat
  width : Nat
  bitField : Bool := false
  deriving DecidableEq, Repr

def Span.rename (key : Nat → Nat) (s : Span) : Span := { s with typeId := key s.typeId }

def Span.shift (base : Nat) (s : Span) : Span := { s with start := base + s.start }

def Member.span (m : Member) : Span := ⟨m.typeId, m.start, m.width, m.bitField⟩

/-- A direct selection in coordinates relative to the enclosing type. -/
def Shape.select? : Shape → Selector → Option Span
  | .record _ _ ms, .field i => ms[i]?.map Member.span
  | .arrayType bytes count elem, .element i =>
    if i < count then
      let width := 8 * (bytes / count)
      some ⟨elem, i * width, width, false⟩
    else none
  | .modified _ (some n) t, .unmodify => some ⟨t, 0, 8 * n, false⟩
  | _, _ => none

/-- Descend only within object storage. This operation never follows a pointer. -/
def Span.descend? (table : ABI) (outer : Span) : List Selector → Option Span
  | [] => ((table outer.typeId).bind Shape.bytes).map fun _ => outer
  | sel :: rest => do
    let shape ← table outer.typeId
    let child ← shape.select? sel
    if outer.bitField = true ∨ child.width = 0 ∨ child.start + child.width > outer.width then
      none
    else Span.descend? table (child.shift outer.start) rest

/-- Query a validated table. An empty path selects the complete root object. -/
def project? (table : ABI) (root : Nat) (path : List Selector) : Option Span := do
  let shape ← table root
  let size ← shape.bytes
  if size == 0 then none
  else Span.descend? table ⟨root, 0, 8 * size, false⟩ path

end Silmaril.Dwarf.Types
