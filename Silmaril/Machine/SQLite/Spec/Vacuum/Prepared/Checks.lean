module

import Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Thms
meta import Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Defs

/-! Pure controller trials. The callback records requests and models journal
bytes through activation. There is no operating system or pager. -/
meta section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum

private def source (version : UInt32) : Bytes :=
  Bytes.ofList (File.Write.headerFor 1 {userVersion := version} ++
    [13, 0, 0, 0, 0, 2, 0, 0] ++ List.replicate (512 - 108) 0)

private structure State where
  db : Bytes
  calls : List Rollback.Op := []
  journal : Option Bytes := none

private def view : Activation.Observations State :=
  ⟨fun s => .lock ∈ s.calls, State.db, State.journal⟩

/-- Report even a stale comparison as successful unless explicitly refused.
A failure reply can follow a complete effect. -/
private def reply (locked : Bytes) (fail : Option Rollback.Op)
    (p : Input) (op : Rollback.Op) : StateM State Bool := fun s =>
  let t := {s with calls := s.calls ++ [op]}
  let after := match op with
    | .lock => {t with db := locked}
    | .writeBody => {t with journal := some (Activation.inactive p.undo)}
    | .activate => {t with journal := t.journal.map (Activation.activateByte p.undo)}
    | _ => t
  (fail != some op, after)

private def controls : Bool := Id.run do
  let some p := prepare? (source 73) 512 42 | return false
  let some q := prepare? (source 72) 512 42 | return false
  if p.undo == q.undo || Undo.checksum p.nonce (File.View.ofBytes p.source) !=
      Undo.checksum q.nonce (File.View.ofBytes q.source) then return false
  let start : State := {db := p.source}
  -- Only the post-lock observation differs. The raw callback always says yes.
  let (refusal, stale) := run p view (reply q.source none) start
  if refusal != .error .checkSource || stale.calls != [.lock, .checkSource] ||
      stale.journal.isSome then return false
  let (ok, done) := run p view (reply p.source none) start
  if ok != .ok () || done.calls != Rollback.schedule then return false
  for (op, i) in Rollback.schedule.zipIdx do
    let (status, stopped) := run p view (reply p.source (some op)) start
    if status != .error op || stopped.calls != Rollback.schedule.take (i + 1) then return false
    if op == .syncCreate && stopped.journal != some (Activation.inactive p.undo) then return false
    if (op == .activate || op == .syncActive) && stopped.journal != some p.undo then return false
  return true

#guard controls
#guard (prepare? Bytes.empty 512 42).isNone
#guard (prepare? (source 73) 513 42).isNone

end Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Checks
