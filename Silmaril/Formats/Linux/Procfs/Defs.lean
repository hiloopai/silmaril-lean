module

public import Silmaril.Formats.Linux.Pagemap

/-! A typed, deliberately shallow model of the process-specific `/proc/PID` entries
listed in Linux `Documentation/filesystems/proc.rst` Table 1-1.  The payload
records preserve bytes for formats whose grammar is versioned, escaped, or
racy.  Availability is separate from an empty payload. -/

@[expose] public section
namespace Silmaril.Formats.Linux.Procfs

structure Pid where
  value : Nat
  deriving DecidableEq, Repr

structure ByteText where
  bytes : List UInt8
  deriving DecidableEq, Repr

structure ClearRefsAst where
  command : Option Nat
  raw : ByteText
  deriving DecidableEq, Repr

structure CmdlineAst where
  arguments : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure CpuAst where
  current : Option Nat
  last : Option Nat
  raw : ByteText
  deriving DecidableEq, Repr

structure CwdAst where
  target : ByteText
  deriving DecidableEq, Repr

structure EnvironAst where
  bindings : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure ExeAst where
  target : ByteText
  deriving DecidableEq, Repr

structure FdChildAst where
  number : Option Nat
  raw : ByteText
  deriving DecidableEq, Repr

structure FdAst where
  descriptors : List FdChildAst
  deriving DecidableEq, Repr

structure MapsRowAst where
  start : Option Nat
  stop : Option Nat
  permissions : ByteText
  offset : Option Nat
  device : ByteText
  inode : Option Nat
  pathname : Option ByteText
  rawTail : ByteText
  deriving DecidableEq, Repr

structure MapsAst where
  records : List MapsRowAst
  raw : ByteText
  deriving DecidableEq, Repr

structure MemAst where
  offset : Nat
  bytes : ByteText
  deriving DecidableEq, Repr

structure RootAst where
  target : ByteText
  deriving DecidableEq, Repr

structure StatAst where
  fields : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure StatmAst where
  sizePages : Option Nat
  residentPages : Option Nat
  sharedPages : Option Nat
  textPages : Option Nat
  libraryPages : Option Nat
  dataPages : Option Nat
  dirtyPages : Option Nat
  raw : ByteText
  deriving DecidableEq, Repr

structure StatusAst where
  fields : List (ByteText × ByteText)
  raw : ByteText
  deriving DecidableEq, Repr

structure WchanAst where
  symbol : ByteText
  raw : ByteText
  deriving DecidableEq, Repr

inductive PagemapError where
  | pidMismatch (expected actual : Nat)
  deriving DecidableEq, Repr

structure PagemapAst (pid : Pid) where
  capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture
  pid_eq : capture.metadata.pid = pid.value

/-- Build the proc entry bridge and check that `/proc/PID` agrees with capture metadata. -/
def PagemapAst.ofCapture (pid : Pid)
    (capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture) :
    Except PagemapError (PagemapAst pid) :=
  if h : capture.metadata.pid = pid.value then
    .ok { capture := capture, pid_eq := h }
  else
    .error (.pidMismatch pid.value capture.metadata.pid)

def PagemapAst.parsed {pid : Pid} (ast : PagemapAst pid) :
    Except Silmaril.Formats.Linux.Pagemap.CaptureError
      Silmaril.Formats.Linux.Pagemap.PageTableState :=
  Silmaril.Formats.Linux.Pagemap.PageTableState.parse ast.capture

structure StackAst where
  lines : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure SmapsAst where
  records : List MapsRowAst
  raw : ByteText
  deriving DecidableEq, Repr

structure SmapsRollupAst where
  fields : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure NumaMapsAst where
  records : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

inductive EntryKind where
  | clearRefs | cmdline | cpu | cwd | environ | exe | fd | maps | mem | root
  | stat | statm | status | wchan | pagemap | stack | smaps | smapsRollup | numaMaps
  deriving DecidableEq, Repr

/-- The documented spelling. Legacy rows such as `cpu` are not claims about current availability. -/
def EntryKind.name : EntryKind → String
  | .clearRefs => "clear_refs"
  | .cmdline => "cmdline"
  | .cpu => "cpu"
  | .cwd => "cwd"
  | .environ => "environ"
  | .exe => "exe"
  | .fd => "fd"
  | .maps => "maps"
  | .mem => "mem"
  | .root => "root"
  | .stat => "stat"
  | .statm => "statm"
  | .status => "status"
  | .wchan => "wchan"
  | .pagemap => "pagemap"
  | .stack => "stack"
  | .smaps => "smaps"
  | .smapsRollup => "smaps_rollup"
  | .numaMaps => "numa_maps"


/-- Checked decoder for the exact runtime names in Table 1-1. -/
def EntryKind.ofName : String → Option EntryKind
  | "clear_refs" => some .clearRefs
  | "cmdline" => some .cmdline
  | "cpu" => some .cpu
  | "cwd" => some .cwd
  | "environ" => some .environ
  | "exe" => some .exe
  | "fd" => some .fd
  | "maps" => some .maps
  | "mem" => some .mem
  | "root" => some .root
  | "stat" => some .stat
  | "statm" => some .statm
  | "status" => some .status
  | "wchan" => some .wchan
  | "pagemap" => some .pagemap
  | "stack" => some .stack
  | "smaps" => some .smaps
  | "smaps_rollup" => some .smapsRollup
  | "numa_maps" => some .numaMaps
  | _ => none

/-- The Table 1-1 rows, in documentation order. -/
def table11 : List EntryKind :=
  [.clearRefs, .cmdline, .cpu, .cwd, .environ, .exe, .fd, .maps, .mem, .root,
   .stat, .statm, .status, .wchan, .pagemap, .stack, .smaps, .smapsRollup, .numaMaps]

inductive Availability (α : Type) where
  | absent
  | unavailable
  | present (value : α)
  deriving Repr

/-- Presence is observable independently of the payload value. -/
def Availability.isPresent {α : Type} : Availability α → Bool
  | .absent | .unavailable => false
  | .present _ => true


/-! The process PID indexes the pagemap payload, making a mismatched present
capture unrepresentable through `Entry` and `TypedProcPath`. -/
def Payload (pid : Pid) : EntryKind → Type
  | .clearRefs => ClearRefsAst
  | .cmdline => CmdlineAst
  | .cpu => CpuAst
  | .cwd => CwdAst
  | .environ => EnvironAst
  | .exe => ExeAst
  | .fd => FdAst
  | .maps => MapsAst
  | .mem => MemAst
  | .root => RootAst
  | .stat => StatAst
  | .statm => StatmAst
  | .status => StatusAst
  | .wchan => WchanAst
  | .pagemap => PagemapAst pid
  | .stack => StackAst
  | .smaps => SmapsAst
  | .smapsRollup => SmapsRollupAst
  | .numaMaps => NumaMapsAst

structure Entry (pid : Pid) (k : EntryKind) where
  payload : Availability (Payload pid k)

def Entry.mkPagemap (pid : Pid)
    (capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture) :
    Except PagemapError (Entry pid .pagemap) :=
  (PagemapAst.ofCapture pid capture).map fun ast =>
    { payload := .present ast }

abbrev ProcEntry := (pid : Pid) × (k : EntryKind) × Entry pid k

def Entry.path (pid : Pid) (k : EntryKind) (_entry : Entry pid k) : String :=
  "/proc/" ++ toString pid.value ++ "/" ++ k.name

def kindOf : ProcEntry → EntryKind := fun ⟨_, k, _⟩ => k

def pathOf : ProcEntry → String := fun ⟨pid, k, entry⟩ => Entry.path pid k entry

inductive RootKind where
  | kpageflags | kpagecount | kpagecgroup
  deriving DecidableEq, Repr

def RootKind.procFile : RootKind → Silmaril.Formats.Linux.Pagemap.ProcFile
  | .kpageflags => .kpageflags
  | .kpagecount => .kpagecount
  | .kpagecgroup => .kpagecgroup

def RootKind.name : RootKind → String
  | .kpageflags => "kpageflags"
  | .kpagecount => "kpagecount"
  | .kpagecgroup => "kpagecgroup"

def RootPayload : RootKind → Type
  | .kpageflags => Silmaril.Formats.Linux.Pagemap.KPageFlags
  | .kpagecount => Silmaril.Formats.Linux.Pagemap.KPageCount
  | .kpagecgroup => Silmaril.Formats.Linux.Pagemap.KPageCgroup

structure RootCapture (k : RootKind) where
  capture : Silmaril.Formats.Linux.Pagemap.WordCapture
  order : Silmaril.Formats.Linux.Pagemap.ByteOrder

def RootCapture.layout {k : RootKind} (root : RootCapture k) :
    Except Silmaril.Formats.Linux.Pagemap.WordError
      Silmaril.Formats.Linux.Pagemap.WordLayout :=
  Silmaril.Formats.Linux.Pagemap.WordLayout.ofCapture root.order root.capture

def RootCapture.ofCapture (k : RootKind) (order : Silmaril.Formats.Linux.Pagemap.ByteOrder)
    (capture : Silmaril.Formats.Linux.Pagemap.WordCapture) : RootCapture k :=
  { capture := capture
    order := order }

def RootCapture.lookup (k : RootKind) (root : RootCapture k)
    (key : Silmaril.Formats.Linux.Pagemap.PFN) :
    Except Silmaril.Formats.Linux.Pagemap.WordError
      (Silmaril.Prelude.Cell (RootPayload k)) :=
  match k with
  | .kpageflags => root.layout.map fun layout =>
      Silmaril.Formats.Linux.Pagemap.ProcFile.kpageflags.lookupWords layout key
  | .kpagecount => root.layout.map fun layout =>
      Silmaril.Formats.Linux.Pagemap.ProcFile.kpagecount.lookupWords layout key
  | .kpagecgroup => root.layout.map fun layout =>
      Silmaril.Formats.Linux.Pagemap.ProcFile.kpagecgroup.lookupWords layout key

inductive ProcPath where
  | root
  | rootFile (entry : RootKind)
  | process (pid : Pid)
  | processFile (pid : Pid) (entry : EntryKind)
  deriving DecidableEq, Repr

def ProcPath.name : ProcPath → String
  | .root => "/proc"
  | .rootFile entry => "/proc/" ++ entry.name
  | .process pid => "/proc/" ++ toString pid.value
  | .processFile pid entry => "/proc/" ++ toString pid.value ++ "/" ++ entry.name

inductive TypedProcPath where
  | rootFile (entry : RootKind) (payload : RootCapture entry)
  | processFile (pid : Pid) (entry : EntryKind) (payload : Entry pid entry)

def TypedProcPath.path : TypedProcPath → String
  | .rootFile entry _ => ProcPath.name (.rootFile entry)
  | .processFile pid entry _ => ProcPath.name (.processFile pid entry)

theorem path_dispatch (entry : ProcEntry) :
    pathOf entry = "/proc/" ++ toString entry.1.value ++ "/" ++ entry.2.1.name := by
  rcases entry with ⟨pid, k, entry⟩
  rfl

end Silmaril.Formats.Linux.Procfs
