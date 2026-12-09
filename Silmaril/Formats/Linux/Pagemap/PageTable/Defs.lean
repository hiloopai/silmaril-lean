module

public import Silmaril.Formats.Linux.Pagemap.Capture.Defs

/-! Join one process's virtual-page observations to independently captured PFN records. -/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

/-- Producer information supplied by the caller. The base page shift is distinct from
the historical shift field in an individual pagemap record. -/
structure CaptureMetadata where
  pid : Nat
  basePageShift : Nat
  byteOrder : ByteOrder
  context : Context
  deriving DecidableEq, Repr

/-- Convert a virtual byte address to the pagemap key for this capture. -/
def CaptureMetadata.virtualPage (metadata : CaptureMetadata) (address : Nat) : VirtualPage :=
  ⟨address / 2 ^ metadata.basePageShift⟩

/-- Input availability of an independently sampled physical source. -/
inductive SourceCapture where
  | uncaptured
  | unavailable
  | captured (windows : List WordCapture)

/-- Parsed availability of an independently sampled physical source. -/
inductive CapturedSource (α : Type) where
  | uncaptured
  | unavailable
  | captured (index : WindowIndex α)

/-- Result of querying one source at one PFN. `observed` includes every parsed zero. -/
inductive SourceObservation (α : Type) where
  | uncaptured
  | unavailable
  | outOfWindow
  | observed (record : α)
  deriving DecidableEq, Repr

def SourceObservation.toOption {α : Type} : SourceObservation α → Option α
  | .observed record => some record
  | _ => none

def CapturedSource.lookup {α : Type} (source : CapturedSource α) (key : Nat) : SourceObservation α :=
  match source with
  | .uncaptured => .uncaptured
  | .unavailable => .unavailable
  | .captured index =>
    match index.lookup key with
    | some record => .observed record
    | none => .outOfWindow

def SourceCapture.parse (source : SourceCapture) (file : ProcFile) (order : ByteOrder) :
    Except WindowError (CapturedSource file.Record) :=
  match source with
  | .uncaptured => .ok .uncaptured
  | .unavailable => .ok .unavailable
  | .captured windows => (file.parseWindows order windows).map .captured

/-- One input capture for a process. Each list uses that file's own offsets. -/
structure PageTableCapture where
  metadata : CaptureMetadata
  pagemap : List WordCapture
  kpageflags : SourceCapture := .uncaptured
  kpagecount : SourceCapture := .uncaptured
  kpagecgroup : SourceCapture := .uncaptured

structure CaptureError where
  file : ProcFile
  reason : WindowError
  deriving DecidableEq, Repr

/-- Independently observed metadata at a physical frame key. -/
structure PhysicalPageState where
  pfn : PFN
  flags : SourceObservation KPageFlags
  count : SourceObservation KPageCount
  cgroup : SourceObservation KPageCgroup
  deriving DecidableEq, Repr

/-- The captured record at one virtual page, its interpretation, and the observations
at its disclosed frame key, if any. Aliases can refer to the same frame observations. -/
structure PageState where
  virtualPage : VirtualPage
  raw : Raw
  observation : Except InterpretError Observation
  physical : Option PhysicalPageState

/-- Parsed proc observations for one process. Each source can be sampled independently. -/
structure PageTableState where
  metadata : CaptureMetadata
  pagemap : WindowIndex Raw
  kpageflags : CapturedSource KPageFlags
  kpagecount : CapturedSource KPageCount
  kpagecgroup : CapturedSource KPageCgroup

namespace PageTableState

/-- Parse all selected windows. The first parse or ordering failure identifies its file. -/
def parse (capture : PageTableCapture) : Except CaptureError PageTableState := do
  let order := capture.metadata.byteOrder
  let pagemap ← (.pagemap : ProcFile).parseWindows order capture.pagemap
    |>.mapError (CaptureError.mk .pagemap)
  let flags ← capture.kpageflags.parse .kpageflags order
    |>.mapError (CaptureError.mk .kpageflags)
  let count ← capture.kpagecount.parse .kpagecount order
    |>.mapError (CaptureError.mk .kpagecount)
  let cgroup ← capture.kpagecgroup.parse .kpagecgroup order
    |>.mapError (CaptureError.mk .kpagecgroup)
  return ⟨capture.metadata, pagemap, flags, count, cgroup⟩

def lookupPagemap (state : PageTableState) (page : VirtualPage) : Option Raw :=
  state.pagemap.lookup page.number

def lookupKPageFlags (state : PageTableState) (pfn : PFN) : SourceObservation KPageFlags :=
  state.kpageflags.lookup pfn.number

def lookupKPageCount (state : PageTableState) (pfn : PFN) : SourceObservation KPageCount :=
  state.kpagecount.lookup pfn.number

def lookupKPageCgroup (state : PageTableState) (pfn : PFN) : SourceObservation KPageCgroup :=
  state.kpagecgroup.lookup pfn.number

/-- Query the three physical sources independently. A returned state can contain
three missing observations. -/
def lookupPhysical (state : PageTableState) (pfn : PFN) : PhysicalPageState :=
  ⟨pfn, state.lookupKPageFlags pfn, state.lookupKPageCount pfn, state.lookupKPageCgroup pfn⟩

end PageTableState

/-- Only a disclosed present location supplies a frame key. -/
def Location.disclosedPFN : Location → Option PFN
  | .present (.disclosed pfn) => some ⟨pfn.toNat⟩
  | _ => none

/-- Interpretation errors supply no frame key. -/
def observedPFN (result : Except InterpretError Observation) : Option PFN :=
  (result.map Observation.location).toOption.bind Location.disclosedPFN

/-- Look up a captured virtual page and join it to any independently captured PFN
metadata. The outer `Option` distinguishes a gap from a captured all-zero record. -/
def PageTableState.lookupPage (state : PageTableState) (page : VirtualPage) : Option PageState :=
  (state.lookupPagemap page).map fun raw =>
    let observation := interpret state.metadata.context raw
    ⟨page, raw, observation, (observedPFN observation).map state.lookupPhysical⟩

end Silmaril.Formats.Linux.Pagemap
