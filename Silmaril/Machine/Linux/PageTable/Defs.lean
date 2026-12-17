module

public import Init.Data.List.Find
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Basic
public import Init.Data.UInt.Basic

/-! # Linux page tables at the mapping level

A geometry specifies exclusive byte-address limits and the supported page
shifts. As in the Prelude page family, shift `h` means `2^h` bytes. Each
mapping covers a half-open virtual interval and translates it to an aligned
physical frame of the same size. A table's virtual intervals are disjoint.

The page store is a partial collection of typed physical frames. Two mappings
to the same frame share a store key. Stores that expose overlapping frames at
different shifts can satisfy `Memory.ByteCoherent` to give one value per
physical byte. See the topic README for the model's scope.
-/

@[expose] public section

namespace Silmaril.Machine.Linux.PageTable

universe u

/-- A contiguous address geometry for one Linux address-space model. -/
structure Geometry where
  virtualLimit : Nat
  physicalLimit : Nat
  pageShifts : List Nat

/-- The aligned byte base of a physical frame of `2^shift` bytes. -/
structure Frame (shift : Nat) where
  base : Nat
  aligned : base % 2 ^ shift = 0

/-- A mapping whose entire virtual and physical intervals fit the geometry. -/
structure Mapping (g : Geometry) (shift : Nat) where
  virtualBase : Nat
  frame : Frame shift
  supported : shift ∈ g.pageShifts
  virtualAligned : virtualBase % 2 ^ shift = 0
  virtualBound : virtualBase + 2 ^ shift ≤ g.virtualLimit
  physicalBound : frame.base + 2 ^ shift ≤ g.physicalLimit

variable {g : Geometry} {shift : Nat}

/-- Membership in the mapping's half-open virtual interval. -/
abbrev Mapping.Covers (m : Mapping g shift) (address : Nat) : Prop :=
  m.virtualBase ≤ address ∧ address < m.virtualBase + 2 ^ shift

/-- A mapping together with its page shift. -/
abbrev Entry (g : Geometry) := (shift : Nat) × Mapping g shift

/-- The two virtual intervals have no byte in common. -/
def Entry.Disjoint (a b : Entry g) : Prop :=
  a.2.virtualBase + 2 ^ a.1 ≤ b.2.virtualBase ∨
    b.2.virtualBase + 2 ^ b.1 ≤ a.2.virtualBase

/-- The mappings for one address space. Physical intervals may overlap. -/
structure Table (g : Geometry) where
  entries : List (Entry g)
  disjoint : entries.Pairwise Entry.Disjoint

/-- A mapping and a byte offset bounded by its page size. -/
structure Hit (g : Geometry) where
  entry : Entry g
  offset : Fin (2 ^ entry.1)

def Hit.virtualAddress (hit : Hit g) : Nat :=
  hit.entry.2.virtualBase + hit.offset.val

def Hit.physicalAddress (hit : Hit g) : Nat :=
  hit.entry.2.frame.base + hit.offset.val

/-- The address equation and membership specification for a translation. -/
def Table.Matches (table : Table g) (address : Nat) (hit : Hit g) : Prop :=
  hit.entry ∈ table.entries ∧ hit.virtualAddress = address

/-- Return the offset within this entry if its virtual interval covers the address. -/
def Entry.lookup (entry : Entry g) (address : Nat) : Option (Hit g) :=
  if h : entry.2.Covers address then
    some ⟨entry, ⟨address - entry.2.virtualBase, by
      have := h.2
      omega⟩⟩
  else none

/-- Scan the mappings for the unique interval covering the address. -/
def Table.lookup (table : Table g) (address : Nat) : Option (Hit g) :=
  table.entries.findSome? (·.lookup address)

/-- Translate a virtual byte address to its physical byte address. -/
def Table.translate (table : Table g) (address : Nat) : Option Nat :=
  (table.lookup address).map Hit.physicalAddress

/-- Partial frame storage for the Prelude family shape. `P shift` is the
payload type for a frame of `2^shift` bytes. -/
abbrev Memory (P : Nat → Type u) := (shift : Nat) → Frame shift → Option (P shift)

variable {P : Nat → Type u}

/-- The byte claims made by supplied physical frame payloads. -/
def Memory.ByteAt (memory : Memory P) (get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8)
    (address : Nat) (byte : UInt8) : Prop :=
  ∃ (shift : Nat) (frame : Frame shift) (page : P shift) (offset : Fin (2 ^ shift)),
    memory shift frame = some page ∧ frame.base + offset.val = address ∧ get shift page offset = byte

/-- All supplied views of a physical byte agree, including views at different shifts. -/
def Memory.ByteCoherent (memory : Memory P)
    (get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8) : Prop :=
  ∀ address a b, memory.ByteAt get address a → memory.ByteAt get address b → a = b

/-- A translation paired with its physical frame's payload. -/
abbrev Resolved (P : Nat → Type u) (g : Geometry) := (hit : Hit g) × P hit.entry.1

/-- Fetch the typed payload for a mapped virtual byte, when the frame is supplied. -/
def Table.resolve (table : Table g) (memory : Memory P) (address : Nat) :
    Option (Resolved P g) :=
  match table.lookup address with
  | none => none
  | some hit => (memory hit.entry.1 hit.entry.2.frame).map fun page => ⟨hit, page⟩

/-- Read the byte at the translated offset within its backing payload. -/
def Table.readByte (table : Table g) (memory : Memory P)
    (get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8) (address : Nat) : Option UInt8 :=
  (table.resolve memory address).map fun ⟨hit, page⟩ => get hit.entry.1 page hit.offset

end Silmaril.Machine.Linux.PageTable
