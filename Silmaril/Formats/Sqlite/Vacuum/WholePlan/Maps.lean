module

public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Defs

/-! Pure mode changes for the canonical full checker's supported schemas.
The provisional maps are derived entirely from forward references in
the newly allocated trees. No provisional image can be a candidate. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.WholePlan

open Integrity
open BTree.Wire.Tree (Limits)

inductive Mode where
  | off | full | incremental
  deriving DecidableEq, Repr

def modeOf (h : File.Header) : Mode :=
  if !h.autoVacuum then .off else if h.incrementalVacuum then .incremental else .full

def requestedSize (source : File.Header) : Option Nat → Nat
  | none => source.pageSize
  | some n => adjustedSize n source.reserved

def targetHeader (db : Supported) (mode : Mode) (size : Nat) : File.Header :=
  let h := { db.image.header with
    pageSize := size, largestRoot := 1, incrementalVacuum := decide (mode = Mode.incremental) }
  let roots := db.objects.countP fun obj => obj.tree?.isSome
  { h with largestRoot := if mode = Mode.off then 0 else pageAddress h (1 + roots) }

def kindByte : File.PointerKind → UInt8
  | .root => 1
  | .free => 2
  | .firstOverflow => 3
  | .nextOverflow => 4
  | .btreeChild => 5

/-- Load forward links before the maps exist. The final full scan must
independently recover these links and validate the stored entries. -/
def populateMaps (bytes : Bytes) (limits : Limits) : Except Failure Bytes := do
  let some image := File.parse? bytes | throw (.rebuild .verification)
  let h := image.header
  let forest ← (WholeImage.load image limits).mapError Failure.stopped
  let trees := forest.trees
  let claims : Ownership.Claims := ⟨trees.map (·.treeClaim), trees.flatMap (·.overflowClaims), ⟨[], []⟩⟩
  let mut data := bytes.data
  for wanted in PointerMap.expected claims (WholeImage.edgesOf trees) do
    if wanted.page == 1 then continue
    let page := File.pointerMapPage h wanted.page
    let offset := 5 * (wanted.page - page - 1)
    let start := (page - 1) * h.pageSize + offset
    unless h.isPointerMapPage page && page < wanted.page &&
        offset + 5 ≤ h.usableSize && start + 5 ≤ data.size do throw (.rebuild .verification)
    let entry := kindByte wanted.entry.kind :: File.Write.be 4 wanted.entry.parent
    for (b, i) in entry.zipIdx do
      data := data.set! (start + i) b
  pure ⟨data⟩

structure ModeCandidate (schema : Report.Schema) (source : Bytes)
    (mode : Mode) (limits : Limits) (pageSize? : Option Nat := none) where
  bytes : Bytes
  before : Verified schema source limits
  after : Verified schema bytes limits
  preserved : InPlace.TransitionAt before.db after.db (requestedSize before.db.image.header pageSize?)
  requested : modeOf after.db.image.header = mode

/-- Request a resolved output mode and optional page size at fixed reserve. This does not
interpret connection pragmas or model their intermediate transactions. -/
def prepareMode (schema : Report.Schema) (source : Bytes) (mode : Mode)
    (limits : Limits := {}) (pageSize? : Option Nat := none) :
    Except Failure (ModeCandidate schema source mode limits pageSize?) := do
  let before ← verify schema source limits
  let options : Options := { pageSize? }
  let (size, _) ← (options.geometry before.db.image.header).mapError Failure.rebuild
  let target := targetHeader before.db mode size
  let draft ← (framePlan before.db target).mapError Failure.rebuild
  let draft ← if target.autoVacuum then populateMaps draft limits else pure draft
  let bytes := InPlace.advanceCounter before.db.image.header.changeCounter draft
  let after ← verify schema bytes limits
  if h : InPlace.TransitionAt before.db after.db (requestedSize before.db.image.header pageSize?) ∧
      modeOf after.db.image.header = mode then
    return ⟨bytes, before, after, h.1, h.2⟩
  else throw .transition

end Silmaril.Formats.Sqlite.Vacuum.WholePlan
