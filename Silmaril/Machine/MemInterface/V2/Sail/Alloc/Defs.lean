module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs

/-! # Allocation and checked access to Sail byte memory

The choices are explicit so a single step is executable. Existentially
quantifying over choices gives the relational interpretation in Models.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc

open Silmaril.X86.MemoryModel.Tso

/-- Permissions travel with an alias. Release authority includes resizing. -/
structure Ref where
  base : Nat
  generation : Nat
  offset : Nat := 0
  readable : Bool := true
  writable : Bool := true
  releasable : Bool := true
  deriving DecidableEq, Repr

abbrev Ptr := Option Ref

def Ref.address (r : Ref) := r.base + r.offset

def Ref.advance (r : Ref) (n : Nat) : Ref := { r with offset := r.offset + n }

def Ref.borrow (r : Ref) : Ref := { r with writable := false, releasable := false }

structure Layout where
  base : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def Layout.disjoint (a b : Layout) : Prop :=
  a.base + a.capacity ≤ b.base ∨ b.base + b.capacity ≤ a.base
  deriving Decidable

def Layout.fits (a : Layout) (requested : Nat) : Prop :=
  0 < a.base ∧ 0 < requested ∧ requested ≤ a.capacity ∧ a.base + a.capacity ≤ 2^64
  deriving Decidable

structure Block extends Layout where
  requested : Nat
  generation : Nat
  deriving DecidableEq, Repr

def Block.ref (b : Block) : Ref := { base := b.base, generation := b.generation }

structure Table where
  live : List Block := []
  next : Nat := 0
  deriving DecidableEq, Repr

/-- Live generations decrease down the list. Disjointness covers *capacity*. -/
def Table.Valid (s : Table) : Prop :=
  (∀ b ∈ s.live, b.toLayout.fits b.requested ∧ b.generation < s.next) ∧
  s.live.Pairwise (fun b c => b.toLayout.disjoint c.toLayout ∧ c.generation < b.generation)

/-- Retirement is permanent when the generation is below the high-water mark. -/
def Table.Dead (s : Table) (g : Nat) : Prop :=
  g < s.next ∧ ∀ b ∈ s.live, b.generation ≠ g

/-- Preservation obligations for allocation, byte operations and other extensions. -/
def Table.SafeAfter (s u : Table) : Prop :=
  (s.Valid → u.Valid) ∧ (∀ g, s.Dead g → u.Dead g)

def Table.lookup (s : Table) (r : Ref) : Option Block :=
  s.live.find? fun b => decide (b.generation = r.generation ∧ b.base = r.base)

def Table.room (s : Table) (a : Layout) (n : Nat) : Prop :=
  a.fits n ∧ ∀ b ∈ s.live, a.disjoint b.toLayout
  deriving Decidable

structure Heap where
  bytes : Mem
  table : Table

def empty : Heap := ⟨fun _ => none, {}⟩

inductive Mode where
  | read | write | inspect | release
  deriving DecidableEq, Repr

def Ref.permits (r : Ref) : Mode → Bool
  | .read | .inspect => r.readable
  | .write => r.writable
  | .release => r.releasable

inductive Violation where
  | null | stale | interior | bounds | permission | unwritten
  deriving DecidableEq, Repr

/-- Overflow is a defined error of the optional array operation. -/
inductive Fault where
  | ub (cause : Violation)
  | overflow
  deriving DecidableEq, Repr

/-- Inspect and release require a base pointer. A zero-length read/write
may start one past the end. All arithmetic before the bound check is exact. -/
def Heap.check (s : Heap) (r : Ref) (mode : Mode) (n : Nat) : Except Fault Block :=
  match s.table.lookup r with
  | none => .error (.ub .stale)
  | some b =>
    if (mode = .release ∨ mode = .inspect) ∧ r.offset ≠ 0 then .error (.ub .interior)
    else if !r.permits mode then .error (.ub .permission)
    else if b.capacity < r.offset + n then .error (.ub .bounds)
    else .ok b

/-- Replace a span by a relative byte function. Other addresses are framed. -/
def overlay (m : Mem) (a : Layout) (data : Mem) : Mem := fun x =>
  if a.base ≤ x ∧ x < a.base + a.capacity then data (x - a.base) else m x

def Heap.retire (s : Heap) (b : Block) : Heap :=
  ⟨overlay s.bytes b.toLayout (fun _ => none),
    { s.table with live := s.table.live.filter fun c => c.generation != b.generation }⟩

/-- Read the prefix from the snapshot before retirement, even for overlapping moves. -/
def contents (m : Mem) (old : Option Block) (n : Nat) (zero : Bool) : Mem := fun i =>
  match old with
  | some b => if i < min n b.capacity then m (b.base + i) else none
  | none => if zero && i < n then some 0 else none

def Heap.install (s : Heap) (a : Layout) (n : Nat) (data : Mem) : Heap :=
  ⟨overlay s.bytes a data, ⟨⟨a, n, s.table.next⟩ :: s.table.live, s.table.next + 1⟩⟩

abbrev Result (α : Type) := Except Fault α × Heap

/-- Commit retirement only on success or on a zero request. A rejected
layout (including base zero) witnesses inability to allocate. -/
def replace (s : Heap) (old : Option Block) (n : Nat) (a : Layout) (zero : Bool) :
    Result Ptr :=
  let rest := old.elim s s.retire
  if n = 0 then (.ok none, rest)
  else if rest.table.room a n then
    (.ok (some (Block.mk a n rest.table.next).ref),
      rest.install a n (contents s.bytes old n zero))
  else (.ok none, s)

def resize (s : Heap) (x : Ptr) (n : Nat) (a : Layout) : Result Ptr :=
  match x with
  | none => replace s none n a false
  | some r => match s.check r .release 0 with
    | .error e => (.error e, s)
    | .ok b => replace s (some b) n a false

def release (s : Heap) (x : Ptr) : Result Unit :=
  match x with
  | none => (.ok (), s)
  | some r => match s.check r .release 0 with
    | .error e => (.error e, s)
    | .ok b => (.ok (), s.retire b)

/-- Increasing levels of nondeterminism in the size observation. -/
inductive SizeRule where
  | exact | guaranteed | weak
  deriving DecidableEq, Repr

def SizeRule.rank : SizeRule → Nat
  | .exact => 0
  | .guaranteed => 1
  | .weak => 2

def SizeRule.report (rule : SizeRule) (b : Block) (guess : Nat) : Nat :=
  match rule with
  | .exact => b.capacity
  | .guaranteed => min b.capacity (max b.requested guess)
  | .weak => min b.capacity guess

inductive Unwritten where
  | unspecified | ub
  deriving DecidableEq, Repr

structure Policy where
  alignment : Nat
  maxRequest : Nat
  sizeRule : SizeRule
  unwritten : Unwritten
  deriving DecidableEq, Repr

/-- The SQLite allocation vocabulary with unconstrained alignment and weak reports. -/
def Policy.generic : Policy := ⟨1, 2^64 - 1, .weak, .unspecified⟩

def Policy.sqlite : Policy := ⟨8, 2^64 - 1, .exact, .unspecified⟩

def Policy.aligned4 : Policy := { Policy.sqlite with alignment := 4 }

/-- Default request limit in the pinned amalgamation. -/
def Policy.pinned : Policy := { Policy.sqlite with maxRequest := 2147483391 }

structure Choice where
  layout : Layout := ⟨0, 0⟩
  rule : SizeRule := .exact
  guess : Nat := 0
  byte : Byte := 0
  deriving DecidableEq, Repr

def Policy.Allows (p : Policy) (n : Nat) (c : Choice) : Prop :=
  (c.layout.base = 0 ∨ (n ≤ p.maxRequest ∧ p.alignment ∣ c.layout.base)) ∧
  c.rule.rank ≤ p.sizeRule.rank
  deriving Decidable

/-- Normalize inadmissible proposals without changing the requested size. -/
def Policy.select (p : Policy) (n : Nat) (c : Choice) : Choice :=
  if p.Allows n c then c else
    { c with
      layout := if n ≤ p.maxRequest ∧ p.alignment ∣ c.layout.base then c.layout else ⟨0, 0⟩
      rule := p.sizeRule }

inductive Op where
  | malloc (n : BitVec 32)
  | malloc64 (n : BitVec 64)
  | realloc (x : Ptr) (n : BitVec 32)
  | realloc64 (x : Ptr) (n : BitVec 64)
  | free (x : Ptr)
  | msize (x : Ptr)
  deriving DecidableEq, Repr

def Op.request : Op → Nat
  | .malloc n | .realloc _ n => n.toInt.toNat
  | .malloc64 n | .realloc64 _ n => n.toNat
  | _ => 0

/-- Candidate for retirement. A failed positive resize does not retire it. -/
def Op.target : Op → Ptr
  | .free x | .realloc x _ | .realloc64 x _ => x
  | _ => none

abbrev Op.Value : Op → Type
  | .free _ => Unit
  | .msize _ => BitVec 64
  | _ => Ptr

abbrev api : Interface := ⟨Op, fun op => Except Fault op.Value⟩

def measure (s : Heap) (x : Ptr) (c : Choice) : Except Fault (BitVec 64) :=
  match x with
  | none => .ok 0
  | some r => (s.check r .inspect 0).map fun b => BitVec.ofNat 64 (c.rule.report b c.guess)

/-- Core semantics before applying a policy. -/
def step (s : Heap) (c : Choice) : (op : Op) → Result op.Value
  | .malloc n => resize s none n.toInt.toNat c.layout
  | .malloc64 n => resize s none n.toNat c.layout
  | .realloc x n => resize s x n.toInt.toNat c.layout
  | .realloc64 x n => resize s x n.toNat c.layout
  | .free x => release s x
  | .msize x => (measure s x c, s)

def run (p : Policy) (s : Heap) (c : Choice) (op : Op) : Result op.Value :=
  step s (p.select op.request c) op

inductive Access where
  | load (x : Ptr)
  | store (x : Ptr) (data : Byte)
  deriving DecidableEq, Repr

abbrev Access.Value : Access → Type
  | .load _ => Byte
  | .store _ _ => Unit

abbrev memory : Interface := ⟨Access, fun a => Except Fault a.Value⟩

/-- Unspecified reads choose independently and never initialize the byte. -/
def access (u : Unwritten) (s : Heap) (arbitrary : Byte) : (a : Access) → Result a.Value
  | .load none | .store none _ => (.error (.ub .null), s)
  | .load (some r) => match s.check r .read 1 with
    | .error e => (.error e, s)
    | .ok _ => match s.bytes r.address with
      | some v => (.ok v, s)
      | none => match u with
        | .unspecified => (.ok arbitrary, s)
        | .ub => (.error (.ub .unwritten), s)
  | .store (some r) v => match s.check r .write 1 with
    | .error e => (.error e, s)
    | .ok _ => (.ok (), { s with bytes := writeMem s.bytes r.address [v] })

abbrev ArraySize := BitVec 64 × BitVec 64

def scaled (a : ArraySize) := a.1.toNat * a.2.toNat

abbrev callocAPI : Interface := ⟨ArraySize, fun _ => Except Fault Ptr⟩

/-- Experimental checked array allocation. Multiply before narrowing. -/
def calloc (p : Policy) (s : Heap) (c : Choice) (a : ArraySize) : Result Ptr :=
  if 2^64 ≤ scaled a then (.error .overflow, s)
  else replace s none (scaled a) (p.select (scaled a) c).layout true

end Silmaril.Machine.MemInterface.V2.Sail.Alloc
