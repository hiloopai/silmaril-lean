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

structure FdAst where
  descriptors : List ByteText
  deriving DecidableEq, Repr

structure MapsAst where
  records : List ByteText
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
  fields : List ByteText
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

structure PagemapAst where
  capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture
  parsed : Except Silmaril.Formats.Linux.Pagemap.CaptureError
    Silmaril.Formats.Linux.Pagemap.PageTableState

/-- Build the proc entry bridge with the existing pagemap capture parser. -/
def PagemapAst.ofCapture (capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture) :
    PagemapAst :=
  { capture := capture
    parsed := Silmaril.Formats.Linux.Pagemap.PageTableState.parse capture }

structure StackAst where
  lines : List ByteText
  raw : ByteText
  deriving DecidableEq, Repr

structure SmapsAst where
  records : List ByteText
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

/-- The runtime spelling. `smaps_rollup` is retained exactly as the ABI name. -/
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

/-- One typed AST per Table 1-1 row. -/
def Payload : EntryKind → Type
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
  | .pagemap => PagemapAst
  | .stack => StackAst
  | .smaps => SmapsAst
  | .smapsRollup => SmapsRollupAst
  | .numaMaps => NumaMapsAst

inductive Availability (α : Type) where
  | absent
  | unavailable
  | present (value : α)
  deriving Repr

/-- Presence is observable independently of the payload value. -/
def Availability.isPresent {α : Type} : Availability α → Bool
  | .absent | .unavailable => false
  | .present _ => true


structure Entry (k : EntryKind) where
  pid : Pid
  payload : Availability (Payload k)

abbrev ProcEntry := (k : EntryKind) × Entry k

def Entry.path (k : EntryKind) (entry : Entry k) : String :=
  "/proc/" ++ toString entry.pid.value ++ "/" ++ k.name

def kindOf : ProcEntry → EntryKind := fun ⟨k, _⟩ => k

def pathOf : ProcEntry → String := fun ⟨k, entry⟩ => Entry.path k entry

theorem path_dispatch (entry : ProcEntry) :
    pathOf entry = "/proc/" ++ toString entry.2.pid.value ++ "/" ++ (kindOf entry).name := by
  rcases entry with ⟨k, entry⟩
  rfl

end Silmaril.Formats.Linux.Procfs
