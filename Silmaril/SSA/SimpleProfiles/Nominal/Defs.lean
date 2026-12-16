module

public import Silmaril.SSA.SimpleProfiles.Syntax
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Layout
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Syntax

/-! # Body-indexed signatures for Neel Krishnaswami's λ_iter

The executable uses scalar bits. A body also fixes the nominal types,
record layouts and admitted calls used to interpret those bits.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI.Nominal (LayoutEnv Extent Field Record Storage)
open SQLite.CallsABI.Nominal renaming Body → Spec, Ty → SortTy, Site → Callee

/-- Scalar object names in a translation unit (including typedef names).
No scalar alias may shadow a record or have two interpretations. -/
structure Schema where
  spec : Spec
  records : LayoutEnv
  aliases : List (String × SortTy)

def Schema.WF (s : Schema) : Prop :=
  s.spec.WF ∧ SQLite.CallsABI.Nominal.layoutsOK s.spec.types s.records = true ∧
  (s.aliases.map Prod.fst).Nodup ∧ ∀ a ∈ s.aliases,
    a.1 ≠ "" ∧ a.1 ∉ s.records.map Record.name ∧ a.2 ∈ s.spec.types
  deriving Decidable

/-- Follow names through embedded records, without unfolding pointer fields. -/
def resolve (rs : LayoutEnv) (tag : String) : List String → Option (Nat × Storage)
  | [] => some (0, .embedded tag)
  | name :: path => do
    let parent ← rs.find? (fun r => r.name == tag)
    let f ← parent.fields.find? (fun f => f.name == name)
    match f.storage with
    | .scalar t => if path.isEmpty then return (f.offset, .scalar t) else none
    | .embedded child =>
      let (off, t) ← resolve rs child path
      return (f.offset + off, t)

inductive Place where
  | field (path : List String)
  | element (index : Nat)
  deriving DecidableEq, Repr

/-- The required live extent covers the enclosing record or the buffer
through the selected element. Element zero also describes an out-parameter. -/
def Schema.cell? (s : Schema) (tag : String) (place : Place) :
    Option (Extent × Nat × SortTy) := do
  match place with
  | .field path =>
    let r ← s.records.find? (fun r => r.name == tag)
    let (off, .scalar t) ← resolve s.records tag path | none
    let n := byteCount t.erase
    guard (decide (r.extent.contains ⟨n, n⟩ off))
    return (r.extent, off, t)
  | .element i =>
    let (_, t) ← s.aliases.find? (fun a => a.1 == tag)
    let n := byteCount t.erase
    return (⟨(i + 1) * n, n⟩, i * n, t)

variable {s : Schema}

structure Ptr (s : Schema) where
  tag : String
  known : SortTy.ptr tag ∈ s.spec.types

def Ptr.sort (p : Ptr s) : s.spec.Sort := ⟨.ptr p.tag, p.known⟩

structure Cell (s : Schema) where
  ptr : Ptr s
  place : Place
  extent : Extent
  off : Nat
  value : s.spec.Sort
  layout : s.cell? ptr.tag place = some (extent, off, value.val)

/-- Check the proposed binding of an observed byte access to a nominal
member. Width agreement alone cannot establish this binding. -/
def Schema.recoverCell? (s : Schema) (tag : String) (place : Place)
    (value : SortTy) (raw : SQLite.CallsABI.Ty) (off : Nat) :
    Option { c : Cell s // s.WF ∧ c.ptr.tag = tag ∧ c.place = place ∧
      c.value.val = value ∧ c.value.val.erase = raw ∧ c.off = off } :=
  if ok : s.WF ∧ SortTy.ptr tag ∈ s.spec.types ∧ value ∈ s.spec.types ∧ value.erase = raw then
    match s.cell? tag place with
    | none => none
    | some (ext, _, _) =>
      if layout : s.cell? tag place = some (ext, off, value) then
        some ⟨⟨⟨tag, ok.2.1⟩, place, ext, off, ⟨value, ok.2.2.1⟩, layout⟩,
          ok.1, rfl, rfl, rfl, ok.2.2.2, rfl⟩
      else none
  else none

/-- Only the address of a declared, zero-offset embedded member may
change nominal pointer sort without changing the address bits. -/
structure First (s : Schema) where
  parent : Ptr s
  child : Ptr s
  field : String
  outer : Extent
  inner : Extent
  layout : resolve s.records parent.tag [field] = some (0, .embedded child.tag)
  parentSize : (s.records.find? (fun r => r.name == parent.tag)).map Record.extent = some outer
  childSize : (s.records.find? (fun r => r.name == child.tag)).map Record.extent = some inner
  fits : outer.contains inner 0

inductive Kind where
  | pure | mem | calls

/-- Each primitive carries its own metadata even in the void-pointer view. -/
inductive Op (s : Schema) : Kind → Type where
  | read (c : Cell s) : Op s .mem
  | write (c : Cell s) : Op s .mem
  | first (f : First s) : Op s .calls
  | invoke (site : Callee s.spec) : Op s .calls

variable {k : Kind}

abbrev TypeCode (s : Schema) := _root_.SSA.Ty s.spec.Sort

def Op.src : Op s k → TypeCode s
  | .read c => .prod (.base c.ptr.sort) .unit
  | .write c => .prod (.base c.ptr.sort) (.prod (.base c.value) .unit)
  | .first f => .prod (.base f.parent.sort) .unit
  | .invoke site => site.decl.sig.src site.wf

def Op.trg : Op s k → TypeCode s
  | .read c => .base c.value
  | .write _ => .unit
  | .first f => .base f.child.sort
  | .invoke site => site.decl.sig.trg site.wf

def Op.bits : Op s k → SQLite.CallsABI.Sig
  | .read c => (Access.load c.value.val.erase c.off).sig
  | .write c => (Access.store c.value.val.erase c.off).sig
  | .first _ => ⟨[.ptr], some .ptr⟩
  | .invoke site => site.decl.sig.erase

/-- No arithmetic on pointers or float encodings. -/
structure Integer (s : Schema) where
  sort : s.spec.Sort
  abi : sort.val.toABI? = some sort.val.erase
  numeric : sort.val.erase ≠ .ptr

inductive Pure (s : Schema) where
  | lit (i : Integer s) (v : i.sort.val.erase.Val)
  | binary (i : Integer s) (op : MLIR.Arith.BinOp)
  | isNull (p : Ptr s)

def Pure.src : Pure s → TypeCode s
  | .lit .. => .unit
  | .binary i _ => .prod (.base i.sort) (.base i.sort)
  | .isNull p => .base p.sort

def Pure.trg : Pure s → TypeCode s
  | .lit i _ | .binary i _ => .base i.sort
  | .isNull _ => .sum .unit .unit

def Pure.bits : Pure s → PureOp
  | .lit i v => .lit i.sort.val.erase v
  | .binary i op => .binary i.sort.val.erase i.numeric op
  | .isNull _ => .isNull

/-- This restricts every base type in the term, even inside products,
dead lets, untaken arms and intermediate operation prototypes. -/
abbrev Schema.typed (s : Schema) (k : Kind) : _root_.SSA.Sig where
  Base := s.spec.Sort
  POp := Pure s
  EOp := Op s k
  psrc := Pure.src
  ptrg := Pure.trg
  esrc := Op.src
  etrg := Op.trg

/-- All executable pointer operands have the single scalar sort `.ptr`.
Operation symbols retain access, projection and callee metadata. -/
def Schema.opaque (s : Schema) (k : Kind) : Dialect := ⟨Op s k, Op.bits⟩

end Silmaril.SSA.SimpleProfiles.Nominal
