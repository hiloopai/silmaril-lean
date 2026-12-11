module

public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs
public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Maps

/-! Pure rollback replay with independently resolved catalogs.
Observations are supplied witnesses. This module cannot authenticate their
origin or publish bytes. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan

open Integrity
open BTree.Wire.Tree (Limits)

abbrev Metadata := List Schema.IndexMetadata.Observation

inductive Failure where
  | binding (why : Resolved.Refusal)
  | vacuum (why : WholePlan.Failure)
  deriving Repr

/-- Physical read, schema binding, full unlimited check and raw VACUUM
projection all reference one snapshot of these exact bytes. -/
structure Verified (file : Bytes) (obs : Metadata) (limits : Limits) where
  snapshot : WholeImage.Snapshot file limits
  read : WholeImage.read file limits = .ok snapshot
  plan : Resolved.Plan snapshot obs
  bound : Resolved.bind snapshot obs = .ok plan
  full : plan.check .full .unlimited = .ok ⟨[], 0⟩
  db : Supported
  decoded : WholePlan.project plan.schema snapshot = .ok db

def verify (file : Bytes) (obs : Metadata) (limits : Limits := {}) :
    Except Failure (Verified file obs limits) :=
  match hr : WholeImage.read file limits with
  | .error why => .error (.vacuum (.stopped why))
  | .ok s => match hb : Resolved.bind s obs with
    | .error why => .error (.binding why)
    | .ok a => match hc : a.check .full .unlimited with
      | .error why => .error (.vacuum (.stopped why))
      | .ok report =>
        if h : report = ⟨[], 0⟩ then
          match hd : WholePlan.project a.schema s with
          | .error why => .error (.vacuum why)
          | .ok db => .ok ⟨s, hr, a, hb, hc.trans (congrArg Except.ok h), db, hd⟩
        else .error (.vacuum (.issues report))

variable {source : Bytes} {input : Metadata} {limits : Limits}

def Verified.declarations (v : Verified source input limits) : List (String × Definition) :=
  v.plan.entries.map fun e => (e.object.row.sql, e.object.definition)

/-- Produce provisional bytes so the caller can acquire independent
index metadata on the output. This step produces no candidate. -/
def proposeMode (before : Verified source input limits) (target : WholePlan.Mode)
    (pageSize? : Option Nat := none) : Except WholePlan.Failure Bytes :=
  WholePlan.draftMode before.db target limits pageSize?

def propose (before : Verified source input limits) : Except WholePlan.Failure Bytes :=
  proposeMode before (WholePlan.modeOf before.db.image.header)

structure Candidate (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (target : WholePlan.Mode := WholePlan.modeOf before.db.image.header)
    (pageSize? : Option Nat := none) where
  after : Verified output obs limits
  preserved : InPlace.TransitionAt before.db after.db (WholePlan.requestedSize before.db.image.header pageSize?)
  mode : WholePlan.modeOf after.db.image.header = target
  declarations : after.declarations = before.declarations

/-- Check a resolved request at fixed reserve. Rebind each current root
on the output, then compare raw observations, headers and resolved meanings.
This function cannot infer pending pragmas from a connection. -/
def replayMode (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (target : WholePlan.Mode) (pageSize? : Option Nat := none) :
    Except Failure (Candidate before output obs target pageSize?) := do
  let header := before.db.image.header
  let options : Options := { pageSize? }
  let _ ← (options.geometry header).mapError (fun why => Failure.vacuum (.rebuild why))
  let after ← verify output obs limits
  if h : InPlace.TransitionAt before.db after.db (WholePlan.requestedSize header pageSize?) ∧
      WholePlan.modeOf after.db.image.header = target ∧
      after.declarations = before.declarations then
    return ⟨after, h.1, h.2.1, h.2.2⟩
  else throw (.vacuum .transition)

/-- The default replay still requires unchanged mode and page size. -/
def replay (before : Verified source input limits) (output : Bytes) (obs : Metadata) :
    Except Failure (Candidate before output obs) :=
  replayMode before output obs (WholePlan.modeOf before.db.image.header)

end Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan
