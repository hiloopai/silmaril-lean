module

public import Silmaril.Formats.Sqlite.Vacuum.Resize.Prepare

/-! Pure replay of VACUUM main INTO a fresh detached image. No pathname
interpretation, source write, or destination publication. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Detached

open BTree.Wire.Tree (Limits)
open Clustered (Verified Profile Failure PrepareFailure)
variable {source : Bytes} {limits : Limits}

/-- SQLite 3.54.1 in the pinned amalgamation. -/
def writerVersion : Nat := 3054001

/-- Already resolved connection settings. The destination is opaque. -/
structure Request where
  into? : Option String
  mode : WholePlan.Mode
  options : Options

structure Intent (before : Verified source limits) (req : Request) : Prop where
  detached : req.into?.isSome = true
  incremental : req.mode = .incremental
  geometry : Resize.Geometry before req.options

def checkIntent (before : Verified source limits) (req : Request) :
    Except Failure (PLift (Intent before req)) := do
  if hi : req.into?.isSome = true then
    if hm : req.mode = .incremental then
      let ⟨h⟩ ← Resize.checkGeometry before req.options
      return ⟨⟨hi, hm, h⟩⟩
    else throw .profile
  else throw .into

structure Replay (before : Verified source limits) (output : Bytes) (req : Request) where
  intent : Intent before req
  after : Verified output limits
  fresh : Profile after .incremental 3 .validated 1024
  transition : ImageTransition before.db after.db 1024 1
  version : after.db.image.header.sqliteVersion = writerVersion
  names : after.binding.names = before.binding.names
  records : after.binding.tree.assembly.entries = before.binding.tree.assembly.entries
  declared : after.rows = before.rows

def replay (before : Verified source limits) (output : Bytes) (req : Request) :
    Except Failure (Replay before output req) := do
  let ⟨intent⟩ ← checkIntent before req
  let after ← Clustered.verify output limits
  if ht : Profile after .incremental 3 .validated 1024 then
    if h : ImageTransition before.db after.db 1024 1 ∧ after.db.image.header.sqliteVersion = writerVersion ∧
        after.binding.names = before.binding.names ∧
        after.binding.tree.assembly.entries = before.binding.tree.assembly.entries ∧
        after.rows = before.rows then
      return ⟨intent, after, ht, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    else throw .transition
  else throw .profile

structure Candidate (source : Bytes) (limits : Limits) (req : Request) where
  before : Verified source limits
  verified : Clustered.verify source limits = .ok before
  bytes : Bytes
  generated : ∃ framed mapped,
    framePlan before.db (Resize.target before) = .ok framed ∧
    WholePlan.populateMaps framed limits = .ok mapped ∧
    bytes = stampHeader 1 (some writerVersion) mapped
  checked : Replay before bytes req
  replayed : replay before bytes req = .ok checked

/-- First commit of a fresh destination. Only independently replayed
bytes leave this builder. Stamp the pinned writer version in the destination. -/
def prepare (source : Bytes) (limits : Limits) (req : Request) :
    Except PrepareFailure (Candidate source limits req) := do
  match hv : Clustered.verify source limits with
  | .error e => throw (.input e)
  | .ok before =>
    let _ ← (checkIntent before req).mapError PrepareFailure.input
    let ⟨mapped, h⟩ ← Resize.frameMapped before
    let bytes := stampHeader 1 (some writerVersion) mapped
    match hr : replay before bytes req with
    | .error e => throw (.output e)
    | .ok c =>
      return ⟨before, hv, bytes, by obtain ⟨f, hf, hm⟩ := h; exact ⟨f, mapped, hf, hm, rfl⟩, c, hr⟩

end Silmaril.Formats.Sqlite.Vacuum.Detached
