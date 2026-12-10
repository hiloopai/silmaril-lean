module

public import Silmaril.Machine.SystemV.Abi.Defs

/-! Closed LP64 object types. Layout does not require a signature, machine state
or tag environment. Scalar formats and the eightbyte algebra are shared with
the native System V implementation. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV

open Silmaril.Machine.SystemV.Abi
open Silmaril.Cerberus.NativeTypes (Scalar Floating IntegerKind Signedness AggregateKind)

structure RecordStyle where
  packed : Bool := false
  /-- Minimum alignment in bytes, including any explicit over-alignment. -/
  alignment : Nat := 1
  deriving Repr, BEq

mutual
  /-- Pointers carry addresses only. Arrays describe objects, including array
  members. C parameter adjustment is a separate operation. -/
  inductive Ty where
    | scalar (s : Scalar)
    | pointer
    | vector (bytes : Nat)
    | complex (component : Floating)
    | array (element : Ty) (length : Nat)
    | record (kind : AggregateKind) (style : RecordStyle) (fields : Members)
    deriving Repr, BEq

  inductive Members where
    | nil
    | member (type : Ty) (rest : Members)
    | bits (base : IntegerKind) (sign : Signedness) (width : Nat) (named : Bool)
        (rest : Members)
    deriving Repr, BEq
end

mutual
  /-- Conservative type query, including all union arms and array element
  types. No active-arm witness or memory observation is needed. -/
  def Ty.containsPointer : Ty → Bool
    | .pointer => true
    | .array elem _ => elem.containsPointer
    | .record _ _ fields => fields.containsPointer
    | .scalar _ | .complex _ | .vector _ => false

  def Members.containsPointer : Members → Bool
    | .nil => false
    | .member t rest => t.containsPointer || rest.containsPointer
    | .bits _ _ _ _ rest => rest.containsPointer
end

def Members.ofList : List Ty → Members := List.foldr Members.member .nil

def Ty.struct (fields : List Ty) (style : RecordStyle := {}) : Ty :=
  .record .struct style (.ofList fields)

def Ty.union (fields : List Ty) (style : RecordStyle := {}) : Ty :=
  .record .union style (.ofList fields)

def Ty.int : Ty := .scalar (.integer .int .signed)
def Ty.double : Ty := .scalar (.floating .binary64)

/-- C array parameters decay once. Member arrays never decay. -/
def Ty.parameter : Ty → Ty
  | .array .. => .pointer
  | t => t

/-- Default promotions on adjusted C argument types. Bit-precise integers,
extended formats, complex and aggregate members are unaffected. -/
def Ty.promote : Ty → Ty
  | .scalar .boolean | .scalar (.integer .char _) | .scalar (.integer .short _) => .int
  | .scalar (.floating .binary32) => .double
  | t => t.parameter

/-- Decide the promotion check without comparing or traversing record bodies. -/
def Ty.isPromoted : Ty → Bool
  | .scalar .boolean | .scalar (.integer .char _) | .scalar (.integer .short _)
  | .scalar (.floating .binary32) | .array .. => false
  | _ => true

/-- Layout of the meaningful bits. A product places its first member at
`offset` bits and its tail at the original base. A sum selects one union arm. -/
inductive Shape where
  | unit | never | boolean | bits (width : Nat)
  | product (offset : Nat) (member rest : Shape)
  | choice (member rest : Shape)
  | array (count strideBits : Nat) (element : Shape)
  deriving Repr, DecidableEq

def Shape.Value : Shape → Type
  | .unit => Unit
  | .never => Empty
  | .boolean => Bool
  | .bits width => BitVec width
  | .product _ a b => a.Value × b.Value
  | .choice a b => Sum a.Value b.Value
  | .array count _ e => Fin count → e.Value

/-- Union discriminants come from the application. They are never stored in
the C object, and cannot in general be recovered from its bytes. -/
def Shape.Tags : Shape → Type
  | .never => Empty
  | .product _ a b => a.Tags × b.Tags
  | .choice a b => Sum a.Tags b.Tags
  | .array count _ e => Fin count → e.Tags
  | _ => Unit

structure Pattern where
  mask : Nat
  payload : Nat
  deriving Repr, DecidableEq

def Pattern.bits (width value : Nat) : Pattern := ⟨2 ^ width - 1, value⟩

def Pattern.insert (p : Pattern) (offset : Nat) (q : Pattern) : Pattern :=
  ⟨p.mask ||| (q.mask <<< offset), p.payload ||| (q.payload <<< offset)⟩

def Shape.encode : (s : Shape) → s.Value → Pattern
  | .unit, _ => ⟨0, 0⟩
  | .never, v => nomatch v
  | .boolean, v => .bits 8 (Bool.toNat v)
  | .bits w, v => .bits w v.toNat
  | .product off a b, v => (b.encode v.2).insert off (a.encode v.1)
  | .choice a _, .inl v => a.encode v
  | .choice _ b, .inr v => b.encode v
  | .array n stride e, v => (List.finRange n).foldl
      (fun p i => p.insert (i.val * stride) (e.encode (v i))) ⟨0, 0⟩

/-- Project a raw image. The checked decoder also tests the pattern, e.g. to
reject invalid boolean representations. -/
def Shape.project : (s : Shape) → s.Tags → Nat → s.Value
  | .unit, _, _ => ()
  | .never, tag, _ => nomatch tag
  | .boolean, _, raw => raw % 256 != 0
  | .bits w, _, raw => BitVec.ofNat w raw
  | .product off a b, tags, raw =>
      (a.project tags.1 (raw >>> off), b.project tags.2 raw)
  | .choice a _, .inl tag, raw => .inl (a.project tag raw)
  | .choice _ b, .inr tag, raw => .inr (b.project tag raw)
  | .array _ stride e, tags, raw => fun i => e.project (tags i) (raw >>> (i.val * stride))

def Pattern.canonical (p : Pattern) : Nat := p.payload &&& p.mask

/-- The source must supply all significant bits. Missing NO_CLASS bytes and
arbitrary padding in supplied bytes are both allowed. -/
def Pattern.Matches (expected observed : Pattern) : Prop :=
  expected.mask &&& observed.mask = expected.mask ∧
  observed.payload &&& expected.mask = expected.canonical
  deriving Decidable

/-- The tag witness for a typed value, including nested union choices. -/
def Shape.tagsOf : (s : Shape) → s.Value → s.Tags
  | .unit, _ | .boolean, _ | .bits _, _ => ()
  | .never, v => nomatch v
  | .product _ a b, v => (a.tagsOf v.1, b.tagsOf v.2)
  | .choice a _, .inl v => .inl (a.tagsOf v)
  | .choice _ b, .inr v => .inr (b.tagsOf v)
  | .array _ _ e, v => fun i => e.tagsOf (v i)

/-- Each component must independently see its own value. This avoids
relying on disjointness of offsets in an arbitrary user-constructed Shape.
The pattern check additionally enforces byte coverage and canonical booleans. -/
def Shape.FieldsAt : (s : Shape) → s.Value → Nat → Prop
  | .unit, _, _ => True
  | .never, v, _ => nomatch v
  | .boolean, v, raw => (raw % 256 != 0) = v
  | .bits w, v, raw => raw % 2 ^ w = v.toNat
  | .product off a b, v, raw => a.FieldsAt v.1 (raw >>> off) ∧ b.FieldsAt v.2 raw
  | .choice a _, .inl v, raw => a.FieldsAt v raw
  | .choice _ b, .inr v, raw => b.FieldsAt v raw
  | .array _ stride e, v, raw => ∀ i, e.FieldsAt (v i) (raw >>> (i.val * stride))

def Shape.Represents (s : Shape) (v : s.Value) (image : Pattern) : Prop :=
  (s.encode v).Matches image ∧ s.FieldsAt v image.payload

def Shape.decode (s : Shape) (tags : s.Tags) (image : Pattern) : Option s.Value :=
  let v := s.project tags image.payload
  if (s.encode v).Matches image then some v else none

mutual
  /-- Preserve member boundaries since class merging is not associative. -/
  inductive ClassTree where
    | atom (object : Object) (bitWidth : Option Nat := none)
    | group (size alignment : Nat) (members : ClassMembers)
    deriving Repr

  inductive ClassMembers where
    | nil
    | cons (offsetBits : Nat) (child : ClassTree) (rest : ClassMembers)
    deriving Repr
end

mutual
  /-- Classify on the enclosing eightbyte grid. `origin` is the absolute
  bit position of its first eightbyte and `off` is relative to that origin.
  A group includes its leading partial eightbyte, so its cleaned classes
  start at a grid boundary. Natural layout aligns groups during placement.
  GNU packing can displace a group. Check its primitive fields at their
  actual positions, allowing bit-fields to share unaligned units.
  The resulting Field is for classification only. -/
  def ClassTree.place : ClassTree → Nat → Nat → Field
    | .atom object width, origin, off =>
        if fieldUnaligned ⟨origin + off, object, width⟩ then
          ⟨off, .memory object.size 1, none⟩
        else ⟨off, { object with align := 1 }, width⟩
    | .group size _ fields, origin, off =>
        let lead := off % 64
        let start := off - lead
        let extent := size + lead / 8
        if extent > 64 then
          ⟨start, .memory extent 1, none⟩
        else
          let children := fields.place (origin + start) lead
          ⟨start, aggregate extent 1 children, none⟩

  def ClassMembers.place : ClassMembers → Nat → Nat → List Field
    | .nil, _, _ => []
    | .cons offset child rest, origin, lead =>
        child.place origin (lead + offset) :: rest.place origin lead
end

structure Layout where
  object : Object
  shape : Shape
  /-- Immediate member offsets in declaration order, in bits. -/
  offsets : List Nat
  /-- Recursive groups with offsets relative to their immediate parent. -/
  tree : ClassTree
  deriving Repr

def Layout.atom (object : Object) (shape : Shape) : Layout :=
  ⟨object, shape, [], .atom object⟩

def Layout.group (size alignment : Nat) (fields : ClassMembers)
    (shape : Shape) (offsets : List Nat) : Layout :=
  let object := if size > 64 then Object.memory size alignment
    else aggregate size alignment (fields.place 0 0)
  ⟨object, shape, offsets, .group size alignment fields⟩

structure RecordTail where
  endBit : Nat
  align : Nat
  shape : Shape
  offsets : List Nat
  fields : ClassMembers

def RecordTail.prepend (tail : RecordTail) (kind : AggregateKind)
    (offset width alignment : Nat) (shape : Option Shape) (child : ClassTree) : RecordTail :=
  let combined := match shape with
    | none => tail.shape
    | some member =>
        if kind == .union then .choice member tail.shape
        else .product offset member tail.shape
  ⟨max (offset + width) tail.endBit, max alignment tail.align, combined,
    offset :: tail.offsets, .cons offset child tail.fields⟩

/-- Natural fields share a storage unit when they fit. A packed nonzero
bit-field may cross unit boundaries. A zero-width barrier still aligns. -/
def bitOffset (packed : Bool) (cursor unitBits width : Nat) : Nat :=
  if width == 0 || (!packed && cursor % unitBits + width > unitBits)
  then alignUp cursor unitBits else cursor

mutual
  def Ty.layout : Ty → Except String Layout
    | .pointer => .ok (.atom .pointer (.bits 64))
    | .scalar s => do
        let l ← s.layout
        let object ← Object.scalar s
        return .atom object (if s == .boolean then .boolean else .bits l.valueBits)
    | .vector bytes => do
        return .atom (← Object.vector bytes) (.bits (8 * bytes))
    | .complex f => do
        unless [.binary16, .binary32, .binary64, .binary128, .x87].contains f do
          throw "unsupported complex component"
        let part := Shape.bits f.layout.valueBits
        let shape := Shape.product 0 part (.product (8 * f.layout.size) part .unit)
        let component := ClassTree.atom (.floating f)
        let fields := ClassMembers.cons 0 component (.cons (8 * f.layout.size) component .nil)
        let obj := complex f
        return ⟨obj, shape, [0, 8 * f.layout.size], .group obj.size obj.align fields⟩
    | .array elem count => do
        let l ← elem.layout
        let size := count * l.object.size
        let stride := 8 * l.object.size
        let fields := if size > 64 || stride == 0 then ClassMembers.nil else
          (List.range count).foldr (fun i rest => .cons (i * stride) l.tree rest) .nil
        return .group size l.object.align fields (.array count stride l.shape) []
    | .record kind style fields => do
        unless validAlignment style.alignment do throw "invalid record alignment"
        let tail ← fields.layout kind style.packed 0
        let alignment := max style.alignment tail.align
        let size := alignUp ((tail.endBit + 7) / 8) alignment
        return .group size alignment tail.fields tail.shape tail.offsets

  def Members.layout : Members → AggregateKind → Bool → Nat → Except String RecordTail
    | .nil, kind, _, cursor =>
        .ok ⟨cursor, 1, if kind == .union then .never else .unit, [], .nil⟩
    | .member t rest, kind, packed, cursor => do
        let l ← t.layout
        let alignment := if packed then 1 else l.object.align
        let off := alignUp cursor (8 * alignment)
        let width := 8 * l.object.size
        let tail ← rest.layout kind packed (if kind == .union then 0 else off + width)
        return tail.prepend kind off width alignment (some l.shape) l.tree
    | .bits base _ width named rest, kind, packed, cursor => do
        if base == .int128 || width > 8 * base.bytes || (named && width == 0) then
          throw "invalid bit-field"
        let off := bitOffset packed cursor (8 * base.bytes) width
        let tail ← rest.layout kind packed (if kind == .union then 0 else off + width)
        return tail.prepend kind off width (if packed || !named then 1 else base.bytes)
          (if named then some (.bits width) else none) (.atom (.integer base.bytes) (some width))
end

/-- Standalone local/global arrays have a stronger alignment than member arrays. -/
def Ty.variableAlignment (t : Ty) (vla : Bool := false) : Except String Nat := do
  let o := (← t.layout).object
  match t with
  | .array .. => return if vla || o.size ≥ 16 then max 16 o.align else o.align
  | _ => return o.align

def Ty.shape (t : Ty) : Shape :=
  match t.layout with | .ok l => l.shape | .error _ => .never

abbrev Ty.Value (t : Ty) := t.shape.Value

end Silmaril.X86.ABI.SysV
