module

public import Silmaril.Machine.Memory.Agrees.Defs
public import Silmaril.SSA.Selection.Defs

/-! A read-only nullable field getter. The join parameter models the SSA
merge. See the SSA guide for attribution to Neel Krishnaswami and for
the separate SelectionDAG and RTL implementations. -/

@[expose] public section
namespace Silmaril.Machine.FieldSelection
open SSA.Selection
open Lean (ToJson FromJson)

abbrev Ptr := BitVec 64

/-- Address registers, word registers and readable memory are disjoint. -/
structure Input where
  di : Nat → Ptr
  si : Regs
  mem : Memory

/-- A byte displacement from the same pointer that the branch tests. -/
structure Getter where
  base : Nat
  offset : Nat
  fallback : Literal
  deriving Repr, DecidableEq, ToJson, FromJson

/-- The value and the sole completed memory access, if any. -/
structure Observation where
  value : Word
  read : Option Span
  deriving Repr, DecidableEq

def span (addr : Nat) : Span := ⟨addr, 4⟩

def read32 (m : Memory) (addr : Nat) : Option Observation :=
  (m.readPacked? (span addr)).map fun packed => ⟨packed.toBitVec, some (span addr)⟩

/-- Source addresses use mathematical addition. -/
def field (m : Memory) (p : Ptr) (offset : Nat) : Option Observation :=
  let a := p.toNat + offset
  if (span a).Fits (2^64) then read32 m a else none

/-- Folded target addressing uses a 64-bit addition. The range guard
restricts this partial semantics, without emitting a runtime bounds check. -/
def loadSI (m : Memory) (p : Ptr) (offset : Nat) : Option Observation :=
  if (span (p.toNat + offset)).Fits (2^64) then
    read32 m (p + BitVec.ofNat 64 offset).toNat
  else none

/-- Independent byte-level postcondition. The null case needs no memory. -/
def Getter.Produces (g : Getter) (i : Input) (o : Observation) : Prop :=
  let p := i.di g.base
  let a := p.toNat + g.offset
  if p = 0 then o = ⟨g.fallback.bits, none⟩
  else (span a).Fits (2^64) ∧ o.read = some (span a) ∧
    ∀ j < 4, i.mem.readByte? (a + j) = some ((PackedNat.ofBitVec o.value).getByte j)

/-- No provenance or alignment model is implicit in this byte-level guard. -/
def Getter.Readable (g : Getter) (i : Input) : Prop :=
  let p := i.di g.base
  let a := p.toNat + g.offset
  p ≠ 0 → (span a).Fits (2^64) ∧ ∀ j < 4, i.mem.readByte? (a + j) ≠ none

/-- A shared diamond with predecessor identity and a typed join parameter. -/
inductive PC (A : Type) where
  | entry
  | arm (isNull : Bool)
  | join (isNull : Bool) (arg : A)

variable {A B : Type}

/-- Labels 0, 1, 2 and 3 denote entry, null, live and merge respectively.
Only the chosen arm runs. -/
def diamond (p : Ptr) (arm : Bool → Option A) (merge : Bool → A → B) :
    SSA.ControlFlow.Driver (PC A) B Nat Unit where
  label
    | .entry => 0
    | .arm b => if b then 1 else 2
    | .join .. => 3
  exit _ := ()
  next
    | .entry => some (.inl (.arm (decide (p = 0))))
    | .arm b => (arm b).map fun a => .inl (.join b a)
    | .join b a => some (.inr (merge b a))

def Getter.arm (g : Getter) (i : Input) (isNull : Bool) : Option Observation :=
  if isNull then some ⟨g.fallback.bits, none⟩ else field i.mem (i.di g.base) g.offset

/-- SSA passes the arm's value to the join. The read travels with it as an observation. -/
def Getter.run (g : Getter) (i : Input) (fuel : Nat) : Option Observation :=
  (diamond (i.di g.base) (g.arm i) (fun _ o => o)).run fuel .entry

/-- Only the SI file is mutable. DI inputs and memory remain in the read-only context. -/
structure Packet where
  si : Regs
  read : Option Span

def Packet.put (s : Regs) (dst : Nat) (o : Observation) : Packet :=
  ⟨write s dst o.value, o.read⟩

def Packet.project (result : Nat) (t : Packet) : Observation :=
  ⟨t.si result, t.read⟩

/-- Reconstruct the whole file from a join argument and the two writes. -/
def install (s : Regs) (tmp dst : Nat) (o : Observation) : Packet :=
  Packet.put (write s tmp o.value) dst o

/-- Accept a proposed inverse only if it regenerates the entire typed plan. -/
def recognize [DecidableEq B] (select : A → B) (candidate : Option A) (plan : B) : Option A :=
  candidate.filter fun a => decide (select a = plan)

/-- Ingest an original normalized record. Re-encoding checks the entire
JSON value. Return both the supplied plan and its recovered parameters. -/
def decode [FromJson B] [ToJson B] (recover : B → Option A) (j : Lean.Json) :
    Option (B × A) :=
  (Lean.fromJson? j).toOption.bind fun plan =>
    if Lean.toJson plan == j then
      (recover plan).map fun recipe => (plan, recipe)
    else none

end Silmaril.Machine.FieldSelection
