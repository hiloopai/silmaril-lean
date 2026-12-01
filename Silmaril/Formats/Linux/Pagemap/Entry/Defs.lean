module

public import Init.Data.UInt.Basic

/-! # Linux pagemap record definitions

See [Entry.md](../Entry.md) for the bit layout and supported profiles.
-/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

/-- Wire positions, named for their use in the v6.15 layout. Older layouts may
give some positions a different meaning. -/
structure WireFlags where
  softDirty : Bool := false       -- bit 55
  exclusive : Bool := false       -- bit 56
  uffd : Bool := false            -- bit 57
  guard : Bool := false           -- bit 58
  reserved : BitVec 2 := 0        -- bits 59–60
  fileOrSharedAnon : Bool := false -- bit 61
  swapped : Bool := false         -- bit 62
  present : Bool := false         -- bit 63
  deriving DecidableEq, Repr

/-- The raw record accepts all combinations of the 64 wire bits. -/
structure Raw where
  payload : BitVec 55
  flags : WireFlags
  deriving DecidableEq, Repr

/-- Decode one word, with bit 0 the least significant bit. -/
def decode (word : UInt64) : Raw :=
  let bits := word.toBitVec
  { payload := bits.extractLsb' 0 55
    flags :=
      { softDirty := bits.getLsbD 55
        exclusive := bits.getLsbD 56
        uffd := bits.getLsbD 57
        guard := bits.getLsbD 58
        reserved := bits.extractLsb' 59 2
        fileOrSharedAnon := bits.getLsbD 61
        swapped := bits.getLsbD 62
        present := bits.getLsbD 63 } }

/-- Bits 55–60, historically the page-shift field. -/
def WireFlags.bits55to60 (flags : WireFlags) : BitVec 6 :=
  flags.reserved ++ BitVec.ofBool flags.guard ++ BitVec.ofBool flags.uffd ++
    BitVec.ofBool flags.exclusive ++ BitVec.ofBool flags.softDirty

/-- Encode every field, including the reserved positions. -/
def encode (raw : Raw) : UInt64 :=
  UInt64.ofBitVec (BitVec.ofBool raw.flags.present ++ BitVec.ofBool raw.flags.swapped ++
    BitVec.ofBool raw.flags.fileOrSharedAnon ++ raw.flags.bits55to60 ++ raw.payload)

/-- The swap-format payload. A kernel special entry can use the same format. -/
structure SwapPayload where
  type : BitVec 5
  offset : BitVec 50
  deriving DecidableEq, Repr

def SwapPayload.decode (payload : BitVec 55) : SwapPayload :=
  ⟨payload.extractLsb' 0 5, payload.extractLsb' 5 50⟩

def SwapPayload.encode (payload : SwapPayload) : BitVec 55 :=
  payload.offset ++ payload.type

/-- The record Linux supplies when the low 55 bits are masked. -/
def Raw.redact (raw : Raw) : Raw := { raw with payload := 0 }

/-! ## Contextual interpretation -/

/-- Bits 55–60 in the 3.5-and-later layouts covered here. The transitional
3.11-era interface requires outside knowledge of the page-shift/soft-dirty mode. -/
inductive FlagLayout where
  | pageShift
  | legacySoftDirty
  | exclusive
  | uffdWp
  | guardWp
  | guardUffdTracking
  deriving DecidableEq, Repr

/-- Policy for an otherwise permitted reader. `restrictedOpen` models the
4.0–4.1 behavior described in the guide, and `maskPayload` the later behavior. -/
inductive PayloadPolicy where
  | disclose
  | restrictedOpen
  | maskPayload
  deriving DecidableEq, Repr

/-- Mode of a VMA in a layout that uses bit 57 for general UFFD tracking. -/
inductive UffdMode where
  | unknown
  | wp
  | rwp
  deriving DecidableEq, Repr

/-- Select the layout and access policy from the producer's kernel and config.
`canSeePayload` represents the capability check used by that profile. -/
structure Context where
  layout : FlagLayout
  policy : PayloadPolicy
  canSeePayload : Bool
  uffdMode : UffdMode := .unknown
  deriving DecidableEq, Repr

/-- A zero disclosed by the kernel and a zero inserted by masking are distinct
observations. -/
inductive PayloadObservation (α : Type) where
  | disclosed (value : α)
  | redacted
  deriving DecidableEq, Repr

inductive UffdObservation where
  | unavailable
  | clear
  | trackedUnknownMode
  | writeProtected
  | readWriteProtected
  deriving DecidableEq, Repr

inductive Location where
  | present (pfn : PayloadObservation (BitVec 55))
  /-- The kernel's swap bit also covers special entries, including migration
  entries and some PTE markers. It alone does not establish disk swap. -/
  | swapped (payload : PayloadObservation SwapPayload)
  /-- No present, swap, or recognized guard entry. This includes VMA holes
  and missing PTEs inside a VMA. -/
  | notPresent
  /-- Guard marker, with its swap-format marker payload and visibility. -/
  | guard (marker : PayloadObservation SwapPayload)
  deriving DecidableEq, Repr

structure Observation where
  location : Location
  pageShift : Option (BitVec 6)
  softDirty : Option Bool
  exclusive : Option Bool
  uffd : UffdObservation
  fileOrSharedAnon : Bool
  deriving DecidableEq, Repr

inductive InterpretError where
  | openDenied
  | presentAndSwapped
  | guardWithoutSwap
  | nonzeroMaskedPayload
  | payloadWithoutPage
  deriving DecidableEq, Repr

def FlagLayout.hasGuard : FlagLayout → Bool
  | .guardWp | .guardUffdTracking => true
  | _ => false

def FlagLayout.hasExclusive : FlagLayout → Bool
  | .pageShift | .legacySoftDirty => false
  | _ => true

def FlagLayout.interpretUffd (layout : FlagLayout) (mode : UffdMode)
    (bit : Bool) : UffdObservation :=
  match layout with
  | .uffdWp | .guardWp => if bit then .writeProtected else .clear
  | .guardUffdTracking =>
    if bit then
      match mode with
      | .wp => .writeProtected
      | .rwp => .readWriteProtected
      | .unknown => .trackedUnknownMode
    else .clear
  | _ => .unavailable

/-- Classify the record under the chosen profile. The checks cover conflicts
in this abstraction. Reserved bits and flags without a meaning in the chosen
layout remain available on the input `Raw`. -/
def interpret (ctx : Context) (raw : Raw) : Except InterpretError Observation := do
  let flags := raw.flags
  let masked := ctx.policy == .maskPayload && !ctx.canSeePayload
  if ctx.policy == .restrictedOpen && !ctx.canSeePayload then
    throw .openDenied
  if masked && raw.payload != 0 then
    throw .nonzeroMaskedPayload
  if flags.present && flags.swapped then
    throw .presentAndSwapped
  let guard := ctx.layout.hasGuard && flags.guard
  if guard && !flags.swapped then
    throw .guardWithoutSwap
  let location ←
    if flags.present then
      pure (.present (if masked then .redacted else .disclosed raw.payload))
    else if flags.swapped then
      let payload := if masked then .redacted else .disclosed (SwapPayload.decode raw.payload)
      pure (if guard then .guard payload else .swapped payload)
    else if raw.payload != 0 then
      throw .payloadWithoutPage
    else
      pure .notPresent
  let legacyShift := ctx.layout == .pageShift
  return
    { location := location
      pageShift := if legacyShift then some flags.bits55to60 else none
      softDirty := if legacyShift then none else some flags.softDirty
      exclusive := if ctx.layout.hasExclusive then some flags.exclusive else none
      uffd := ctx.layout.interpretUffd ctx.uffdMode flags.uffd
      fileOrSharedAnon := flags.fileOrSharedAnon }

/-! ## Bit 56 mapping models -/

/-- `m mm va frame` says an address space maps a frame at virtual page `va`.
Process identity here means address-space identity. -/
abbrev Mapping := Nat → Nat → Nat → Prop

def ExactlyOneMapping (m : Mapping) (mm va frame : Nat) : Prop :=
  m mm va frame ∧ ∀ other addr, m other addr frame → other = mm ∧ addr = va

/-- In the traditional model the bit is exactly the mapping-count-one test. -/
def TraditionalReport (m : Mapping) (mm va frame : Nat) (bit : Bool) : Prop :=
  bit = true ↔ ExactlyOneMapping m mm va frame

def CrossProcessMapping (m : Mapping) (mm : Nat) (allocation : Nat → Prop) : Prop :=
  ∃ frame addr other, allocation frame ∧ m other addr frame ∧ other ≠ mm

/-- The queried frame belongs to this allocation and has the queried mapping.
Every mapping of an allocation member belongs to the querying address space.
Members without mappings and multiple mappings in that address space are allowed. -/
def SameProcessAllocation (m : Mapping) (mm va frame : Nat) (allocation : Nat → Prop) : Prop :=
  m mm va frame ∧ allocation frame ∧ ¬ CrossProcessMapping m mm allocation

/-- A conservative report for a tracked, present mapping. The tracker must
cover actual cross-process mappings. It can also retain a stale maybe-shared
result after outsiders unmap. -/
structure LargeAllocationReport (m : Mapping) (mm va frame : Nat)
    (allocation : Nat → Prop) where
  mapped : m mm va frame
  member : allocation frame
  maybeShared : Bool
  covers : CrossProcessMapping m mm allocation → maybeShared = true

def LargeAllocationReport.bit {m : Mapping} {mm va frame : Nat} {allocation : Nat → Prop}
    (report : LargeAllocationReport m mm va frame allocation) : Bool :=
  !report.maybeShared

/-! ## Shared backing and PTE clearing -/

inductive SharedBacking where
  | neverAllocated
  | resident
  | swappedOut (slot : SwapPayload) (inSwapCache : Bool)
  deriving DecidableEq, Repr

def SharedBacking.hasData : SharedBacking → Bool
  | .neverAllocated => false
  | _ => true

def SharedBacking.inMemory : SharedBacking → Bool
  | .neverAllocated => false
  | .resident => true
  | .swappedOut _ inSwapCache => inSwapCache

/-- A small PTE model for the shared-memory exception. The PTE-only soft-dirty
state travels with a retained PTE. -/
inductive SharedPte where
  | empty
  | present (pfn : BitVec 55) (softDirty : Bool)
  | swap (slot : SwapPayload) (softDirty : Bool)
  deriving DecidableEq, Repr

structure SharedPage where
  backing : SharedBacking
  pte : SharedPte
  vmaSoftDirty : Bool
  deriving DecidableEq, Repr

def SharedPage.clearPte (page : SharedPage) : SharedPage := { page with pte := .empty }

/-- An illustrative pagemap projection for shared memory with disclosed
payloads. The empty PTE case follows the VMA soft-dirty contribution. -/
def SharedPage.observe (page : SharedPage) : Raw :=
  match page.pte with
  | .empty => ⟨0, { softDirty := page.vmaSoftDirty }⟩
  | .present pfn dirty =>
    ⟨pfn, { present := true, fileOrSharedAnon := true, softDirty := page.vmaSoftDirty || dirty }⟩
  | .swap slot dirty =>
    ⟨slot.encode, { swapped := true, softDirty := page.vmaSoftDirty || dirty }⟩

/-- Supplementary results for the same backing offset and observation instant.
`seekDataHere` means SEEK_DATA reports data at that offset. -/
structure SupplementaryObservation where
  seekDataHere : Bool
  mincoreResident : Bool
  deriving DecidableEq, Repr

/-- The file/offset and filesystem must make SEEK_DATA an exact data-vs-hole
test here. The mincore result must faithfully report backing residency
(including the swap cache), with suitable permissions and a stable observation. -/
structure SupplementaryObservation.Accurate (extra : SupplementaryObservation)
    (backing : SharedBacking) : Prop where
  seekData : extra.seekDataHere = backing.hasData
  mincore : extra.mincoreResident = backing.inMemory

end Silmaril.Formats.Linux.Pagemap

end
