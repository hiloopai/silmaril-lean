module

public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs
public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Maps

/-! Pure same-geometry replay with independently resolved catalogs.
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
def propose (before : Verified source input limits) : Except WholePlan.Failure Bytes :=
  WholePlan.draftMode before.db (WholePlan.modeOf before.db.image.header) limits none

structure Candidate (before : Verified source input limits) (output : Bytes) (obs : Metadata) where
  after : Verified output obs limits
  preserved : InPlace.Transition before.db after.db
  mode : WholePlan.modeOf after.db.image.header = WholePlan.modeOf before.db.image.header
  declarations : after.declarations = before.declarations

/-- Replay arbitrary proposed bytes. Rebind each current root on the
output, then compare raw observations, headers and resolved meanings. -/
def replay (before : Verified source input limits) (output : Bytes) (obs : Metadata) :
    Except Failure (Candidate before output obs) := do
  let after ← verify output obs limits
  if h : InPlace.Transition before.db after.db ∧
      WholePlan.modeOf after.db.image.header = WholePlan.modeOf before.db.image.header ∧
      after.declarations = before.declarations then
    return ⟨after, h.1, h.2.1, h.2.2⟩
  else throw (.vacuum .transition)

end Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan
