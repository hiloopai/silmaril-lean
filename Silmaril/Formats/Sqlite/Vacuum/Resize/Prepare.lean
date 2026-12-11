module

public import Silmaril.Formats.Sqlite.Vacuum.Resize.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Resize

open BTree.Wire.Tree (Limits)
open Clustered (Verified PrepareFailure)

/-- The sole root's mode allocation agrees with its address at the new size
(Request.allocation). Pass this target to every page and cell layout step. -/
def target {source : Bytes} {limits : Limits} (before : Verified source limits) : File.Header :=
  { WholePlan.targetHeader before.db .incremental with pageSize := 1024 }

/-- Provisional mapped bytes shared by both destinations. No final
counter or replay verdict is attached to this intermediate result. -/
def frameMapped {source : Bytes} {limits : Limits} (before : Verified source limits) :
    Except PrepareFailure { mapped : Bytes // ∃ framed,
      framePlan before.db (target before) = .ok framed ∧
      WholePlan.populateMaps framed limits = .ok mapped } := do
  match hf : framePlan before.db (target before) with
  | .error e => throw (.layout e)
  | .ok framed =>
    match hm : WholePlan.populateMaps framed limits with
    | .error e => throw (.maps e)
    | .ok mapped => return ⟨mapped, framed, hf, hm⟩

structure Candidate (source : Bytes) (limits : Limits) (opt : Options) (into? : Option String) where
  before : Verified source limits
  verified : Clustered.verify source limits = .ok before
  bytes : Bytes
  generated : ∃ framed mapped,
    framePlan before.db (target before) = .ok framed ∧
    WholePlan.populateMaps framed limits = .ok mapped ∧
    bytes = InPlace.advanceCounter before.db.image.header.changeCounter mapped
  checked : Replay before bytes opt into?
  replayed : replay before bytes opt into? = .ok checked

def prepare (source : Bytes) (limits : Limits) (opt : Options) (into? : Option String) :
    Except PrepareFailure (Candidate source limits opt into?) := do
  if into?.isSome then throw (.input .into)
  match hv : Clustered.verify source limits with
  | .error e => throw (.input e)
  | .ok before =>
    let _ ← (checkRequest before opt into?).mapError PrepareFailure.input
    let ⟨mapped, h⟩ ← frameMapped before
    let bytes := InPlace.advanceCounter before.db.image.header.changeCounter mapped
    match hr : replay before bytes opt into? with
    | .error e => throw (.output e)
    | .ok c =>
      return ⟨before, hv, bytes, by obtain ⟨f, hf, hm⟩ := h; exact ⟨f, mapped, hf, hm, rfl⟩, c, hr⟩

end Silmaril.Formats.Sqlite.Vacuum.Resize
