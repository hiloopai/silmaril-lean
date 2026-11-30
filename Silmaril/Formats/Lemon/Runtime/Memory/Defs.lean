module

public import Silmaril.Formats.Lemon.Runtime.Defs

/-! Byte and ownership contracts for the fixed inline stack configuration. -/

@[expose] public section

namespace Silmaril.Formats.Lemon.Runtime.Memory

variable {C A K S R T V W O Domain : Type}

abbrev Address := Nat
abbrev Bytes := List UInt8

/-- Storage borrowed by the parser or supplied by a matched outer allocator. -/
inductive Storage (Domain : Type) where
  | borrowed (bytes : Nat)
  | heap (domain : Domain)

/-- Bytes denote owned writable storage, even when their values are unspecified.
Release and active-object tokens are logical resources at base addresses.
The active token records the extent and how storage entered the parser API. -/
structure Memory (Domain : Type) where
  bytes : Address → Option UInt8
  owner : Address → Option Domain
  activeObject : Address → Option (Nat × Storage Domain)

structure Field where
  offset : Nat
  width : Nat

def Field.fits (field : Field) (size : Nat) : Prop :=
  0 < field.width ∧ field.offset + field.width ≤ size

def Field.disjoint (left right : Field) : Prop :=
  left.offset + left.width ≤ right.offset ∨ right.offset + right.width ≤ left.offset

/-- The profile describes a single generated build. Capacity is a number of entries
including the sentinel, while object and entry sizes are in bytes. -/
structure Layout where
  pointerBits : Nat
  allocSizeBits : Nat
  convention : String
  objectSize : Nat
  objectAlign : Nat
  entrySize : Nat
  entryAlign : Nat
  capacity : Nat
  inlineOffset : Nat
  topPtr : Field
  basePtr : Field
  endPtr : Field
  context : Option Field
  extra : Option Field
  control : Field
  major : Field
  minor : Field
  /-- The build exposes the outer allocation/free pair. -/
  heapAPI : Bool
  /-- The generated free wrapper includes its early null return. -/
  nullFree : Bool

def Layout.stack (layout : Layout) : Field :=
  ⟨layout.inlineOffset, layout.capacity * layout.entrySize⟩

def Layout.headerFields (layout : Layout) : List Field :=
  [layout.topPtr, layout.basePtr, layout.endPtr] ++ layout.context.toList ++ layout.extra.toList

def Layout.entryFields (layout : Layout) : List Field :=
  [layout.control, layout.major, layout.minor]

def Layout.WellFormed (layout : Layout) : Prop :=
  0 < layout.pointerBits ∧ 0 < layout.allocSizeBits ∧
  layout.objectSize < 2 ^ layout.allocSizeBits ∧ 0 < layout.capacity ∧
  0 < layout.objectAlign ∧ 0 < layout.entryAlign ∧
  layout.objectSize % layout.objectAlign = 0 ∧
  layout.objectAlign % layout.entryAlign = 0 ∧
  layout.inlineOffset % layout.entryAlign = 0 ∧ layout.entrySize % layout.entryAlign = 0 ∧
  layout.topPtr.width * 8 = layout.pointerBits ∧ layout.basePtr.width = layout.topPtr.width ∧
  layout.endPtr.width = layout.topPtr.width ∧
  (∀ field ∈ layout.stack :: layout.headerFields, field.fits layout.objectSize) ∧
  (layout.stack :: layout.headerFields).Pairwise Field.disjoint ∧
  (∀ field ∈ layout.entryFields, field.fits layout.entrySize) ∧
  layout.entryFields.Pairwise Field.disjoint

/-- Byte order, pointer encoding, and the interpretation of semantic resources are
supplied by the target and grammar. `minor` masks inactive union bytes and padding. -/
structure Encoding (C A K S V W : Type) where
  pointer : Address → Bytes
  context : C → Bytes
  extra : A → Bytes
  control : K → Bytes
  major : S → Bytes
  minor : S → V → List (Option UInt8)
  sentinelMajor : Bytes
  ownsValues : List (Entry K S V) → W → Prop

def Layout.slot (layout : Layout) (base index : Address) : Address :=
  base + layout.inlineOffset + index * layout.entrySize

def Storage.size (layout : Layout) : Storage Domain → Nat
  | .borrowed bytes => bytes
  | .heap _ => layout.objectSize

def Memory.present (mem : Memory Domain) (base size : Nat) : Prop :=
  ∀ i, i < size → ∃ byte, mem.bytes (base + i) = some byte

def Memory.absent (mem : Memory Domain) (base size : Nat) : Prop :=
  ∀ i, i < size → mem.bytes (base + i) = none

def Memory.outside (base size : Nat) (before after : Memory Domain) : Prop :=
  ∀ addr, addr < base ∨ base + size ≤ addr → after.bytes addr = before.bytes addr

def Memory.otherOwners (base : Address) (before after : Memory Domain) : Prop :=
  ∀ addr, addr ≠ base → after.owner addr = before.owner addr

def Memory.otherObjects (base : Address) (before after : Memory Domain) : Prop :=
  ∀ addr, addr ≠ base → after.activeObject addr = before.activeObject addr

def Memory.separateObject (base size : Nat) (mem : Memory Domain) : Prop :=
  ∀ addr width storage, addr ≠ base → mem.activeObject addr = some (width, storage) →
    addr + width ≤ base ∨ base + size ≤ addr

def Memory.sameObjectFrame (layout : Layout) (base : Address)
    (before after : Memory Domain) : Prop :=
  Memory.outside base layout.objectSize before after ∧ after.owner = before.owner ∧
  Memory.otherObjects base before after

def Block (layout : Layout) (storage : Storage Domain) (base : Address)
    (mem : Memory Domain) : Prop :=
  let size := storage.size layout
  0 < base ∧ base % layout.objectAlign = 0 ∧ layout.objectSize ≤ size ∧
  base + size ≤ 2 ^ layout.pointerBits ∧ mem.present base size ∧
  (match storage with
  | .borrowed _ => True
  | .heap domain => mem.owner base = some domain) ∧ mem.separateObject base size

def Raw (layout : Layout) (storage : Storage Domain) (base : Address)
    (mem : Memory Domain) : Prop :=
  Block layout storage base mem ∧ mem.activeObject base = none

def Memory.reads (mem : Memory Domain) (base : Address) (field : Field)
    (bytes : Bytes) : Prop :=
  bytes.length = field.width ∧ ∀ i (h : i < bytes.length),
    mem.bytes (base + field.offset + i) = some bytes[i]

def Memory.readsOptional (mem : Memory Domain) (base : Address)
    (field : Option Field) (bytes : Bytes) : Prop :=
  ∀ f ∈ field, mem.reads base f bytes

def Memory.readsMasked (mem : Memory Domain) (base : Address) (field : Field)
    (bytes : List (Option UInt8)) : Prop :=
  bytes.length = field.width ∧ ∀ i byte, bytes[i]? = some (some byte) →
    mem.bytes (base + field.offset + i) = some byte

def EntryAt (layout : Layout) (encoding : Encoding C A K S V W) (mem : Memory Domain)
    (addr : Address) (entry : Entry K S V) : Prop :=
  mem.reads addr layout.control (encoding.control entry.control) ∧
  mem.reads addr layout.major (encoding.major entry.major) ∧
  mem.readsMasked addr layout.minor (encoding.minor entry.major entry.minor)

/-- The base, top, and **inclusive** end pointers all point into the inline array.
Slot 0 is the sentinel, whose minor and padding are unconstrained. The live
entries occupy slots 1 through top. Dead slots have no value ownership. -/
def Live (layout : Layout) (encoding : Encoding C A K S V W) (initial : K)
    (storage : Storage Domain) (base : Address) (parser : Parser C A K S V)
    (mem : Memory Domain) (world : W) : Prop :=
  Block layout storage base mem ∧ mem.activeObject base = some (storage.size layout, storage) ∧
  parser.stack.length < layout.capacity ∧
  mem.reads base layout.basePtr (encoding.pointer (layout.slot base 0)) ∧
  mem.reads base layout.topPtr (encoding.pointer (layout.slot base parser.stack.length)) ∧
  mem.reads base layout.endPtr (encoding.pointer (layout.slot base (layout.capacity - 1))) ∧
  mem.reads (layout.slot base 0) layout.control (encoding.control initial) ∧
  mem.reads (layout.slot base 0) layout.major encoding.sentinelMajor ∧
  mem.readsOptional base layout.context (encoding.context parser.context) ∧
  (∀ extra ∈ parser.lastExtra, mem.readsOptional base layout.extra (encoding.extra extra)) ∧
  (∀ i entry, parser.stack[i]? = some entry →
    EntryAt layout encoding mem (layout.slot base (parser.stack.length - i)) entry) ∧
  encoding.ownsValues parser.stack world

inductive CallbackSignature where
  | allocate (sizeBits pointerBits : Nat)
  | release (pointerBits : Nat)
  deriving DecidableEq

structure Callback where
  address : Address
  convention : String
  signature : CallbackSignature

def Callback.valid (layout : Layout) (callback : Callback) (signature : CallbackSignature) : Prop :=
  0 < callback.address ∧ callback.address < 2 ^ layout.pointerBits ∧
  callback.convention = layout.convention ∧ callback.signature = signature

/-- Domain membership and the effects of individual indirect calls are supplied
by the client. The callback addresses are arguments to the wrappers. -/
structure Allocator (Domain W : Type) where
  allocates : Callback → Domain → Prop
  releases : Callback → Domain → Prop
  alloc : Callback → Nat → Memory Domain → W → Option Address → Memory Domain → W → Prop
  free : Callback → Address → Memory Domain → W → Memory Domain → W → Prop

def AllocCall (layout : Layout) (allocator : Allocator Domain W) (callback : Callback)
    (domain : Domain) (before : Memory Domain) (world : W) (result : Option Address)
    (after : Memory Domain) (world' : W) : Prop :=
  callback.valid layout (.allocate layout.allocSizeBits layout.pointerBits) ∧
  allocator.allocates callback domain ∧
  allocator.alloc callback layout.objectSize before world result after world' ∧
  match result with
  | none => after = before
  | some base =>
    before.owner base = none ∧ before.activeObject base = none ∧
    before.absent base layout.objectSize ∧
    Raw layout (.heap domain) base after ∧
    Memory.outside base layout.objectSize before after ∧ Memory.otherOwners base before after ∧
    Memory.otherObjects base before after

def FreeCall (layout : Layout) (allocator : Allocator Domain W) (callback : Callback)
    (domain : Domain) (base : Address) (before : Memory Domain) (world : W)
    (after : Memory Domain) (world' : W) : Prop :=
  callback.valid layout (.release layout.pointerBits) ∧
  allocator.releases callback domain ∧ Raw layout (.heap domain) base before ∧
  allocator.free callback base before world after world' ∧
  after.owner base = none ∧ after.activeObject base = none ∧
  after.absent base layout.objectSize ∧
  Memory.outside base layout.objectSize before after ∧ Memory.otherOwners base before after ∧
  Memory.otherObjects base before after

structure Spec (C A K S R T V W O Domain : Type) where
  layout : Layout
  wellFormed : layout.WellFormed
  encoding : Encoding C A K S V W
  machine : Machine K S R T V
  handler : Handler C A K S R T V W O
  allocator : Allocator Domain W

variable (spec : Spec C A K S R T V W O Domain)

def Spec.live (storage : Storage Domain) (base : Address) (parser : Parser C A K S V)
    (mem : Memory Domain) (world : W) : Prop :=
  Live spec.layout spec.encoding spec.machine.initial storage base parser mem world

/-- The caller transfers raw storage of the configured size and alignment.
The C call receives the pointer and context only. -/
def Spec.init (storage : Storage Domain) (base : Address) (context : C)
    (before after : Memory Domain) (world : W) : Prop :=
  Raw spec.layout storage base before ∧
  spec.live storage base (.init context) after world ∧
  Memory.sameObjectFrame spec.layout base before after

def Spec.alloc (callback : Callback) (domain : Domain) (context : C)
    (before : Memory Domain) (world : W) (result : Option Address)
    (after : Memory Domain) (world' : W) : Prop :=
  spec.layout.heapAPI = true ∧
  ∃ allocated, AllocCall spec.layout spec.allocator callback domain before world result allocated world' ∧
    match result with
    | none => after = allocated
    | some base => spec.init (.heap domain) base context allocated after world'

def Spec.push (storage : Storage Domain) (base : Address) (input : Input S T) (extra : A)
    (parser : Parser C A K S V) (before : Memory Domain) (world : W)
    (parser' : Parser C A K S V) (after : Memory Domain) (world' : W)
    (events : List (Event S R O)) : Prop :=
  spec.live storage base parser before world ∧
  Push spec.machine spec.handler spec.layout.capacity input extra parser world parser' world' events ∧
  spec.live storage base parser' after world' ∧
  Memory.sameObjectFrame spec.layout base before after

/-- Finalize destroys live values and returns raw storage. The surviving bytes
are not a live parser. A caller can give this storage back to Init. -/
def Spec.finalize (storage : Storage Domain) (base : Address) (parser : Parser C A K S V)
    (before : Memory Domain) (world : W) (after : Memory Domain) (world' : W)
    (events : List (Event S R O)) : Prop :=
  spec.live storage base parser before world ∧
  Cleanup spec.handler parser.context parser.lastExtra parser.stack world world' events ∧
  spec.encoding.ownsValues [] world' ∧ Raw spec.layout storage base after ∧
  Memory.sameObjectFrame spec.layout base before after

/-- Free sequences finalization and the matching outer release call. The
configured null branch returns before inspecting or invoking the callback. -/
inductive Spec.free (spec : Spec C A K S R T V W O Domain) (callback : Callback) :
    Option Address → Memory Domain → W → Memory Domain → W → List (Event S R O) → Prop where
  | null {mem : Memory Domain} {world : W}
      (enabled : spec.layout.heapAPI = true) (nullable : spec.layout.nullFree = true) :
      free spec callback none mem world mem world []
  | heap {domain : Domain} {base : Address} {parser : Parser C A K S V}
      {before cleaned after : Memory Domain} {world middle world' : W} {events : List (Event S R O)}
      (enabled : spec.layout.heapAPI = true)
      (finalize : spec.finalize (.heap domain) base parser before world cleaned middle events)
      (release : FreeCall spec.layout spec.allocator callback domain base cleaned middle after world') :
      free spec callback (some base) before world after world' events

end Silmaril.Formats.Lemon.Runtime.Memory
