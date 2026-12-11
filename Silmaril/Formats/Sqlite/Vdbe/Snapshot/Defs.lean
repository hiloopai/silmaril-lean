module

public import Silmaril.Formats.Sqlite.Vdbe.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Defs
public import Silmaril.Formats.Sqlite.Vacuum.InPlace.Defs

/-! Opt-in execution of the two canonical top-level VACUUM programs. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vdbe.Snapshot

open Silmaril.Formats
open Integrity.Integrated (check)

/-- The trusted interpretation must assign rowidAlias only to a genuine
INTEGER PRIMARY KEY alias. Missing DDL and non-table objects fail closed. -/
def aliases (interp : Integrity.Interpretation) (db : Vacuum.Supported) : Bool :=
  db.objects.all fun obj =>
    match obj.schema.sql.bind interp with
    | some (.table t) =>
      obj.schema.type == "table" && obj.schema.name == t.name &&
        t.rowidAlias.any (fun i => decide (i < t.arity))
    | _ => false

inductive Failure where
  | program | state | schema | integrity
  | rebuild (reason : Vacuum.Error)
  | inPlace (reason : Vacuum.InPlace.Failure)
  deriving Repr

inductive Effect (interp : Integrity.Interpretation) (source : Bytes) where
  | replace (plan : Vacuum.InPlace.Candidate interp source)
  | into (filename : String) (result : Vacuum.Result)
      (built : Vacuum.compactInto source {} = .ok result)
      (input : check .full interp source = .pass)
      (output : check .full interp result.bytes = .pass)

def Effect.bytes {interp : Integrity.Interpretation} {source : Bytes} : Effect interp source → Bytes
  | .replace plan => plan.bytes
  | .into _ result _ _ _ => result.bytes

structure Success (interp : Integrity.Interpretation) (source : Bytes) where
  state : State
  halted : state.halted = some 0
  admitted : ∃ db, Vacuum.decodeSupported source = .ok db ∧ aliases interp db = true
  effect : Effect interp source

private def core (p : RawProgram) (s : State) (expected : Instruction) :
    Except Failure State := do
  let some raw := p[s.pc]? | throw .program
  let .name _ := raw.opcode | throw .program
  let some op := decode? raw | throw .program
  if raw.p1 != 0 || raw.p3 != 0 || op != expected then throw .program
  (execute (fun _ _ => none) op s).mapError fun _ => .state

private def vacuum (interp : Integrity.Interpretation) (source : Bytes)
    (reg : Nat) (s : State) : Except Failure (Effect interp source) := do
  if reg == 0 then
    return .replace (← (Vacuum.InPlace.prepare interp source).mapError Failure.inPlace)
  let .text filename := s.registers reg | throw .state
  if filename.isEmpty || filename.contains '\x00' then throw .state
  match hi : check .full interp source with
  | .pass =>
    match hb : Vacuum.compactInto source {} with
    | .error e => throw (.rebuild e)
    | .ok result =>
      match ho : check .full interp result.bytes with
      | .pass => return .into filename result hb hi ho
      | _ => throw .integrity
  | _ => throw .integrity

/-- Only main, fresh VM state, and the exact four- or five-slot layout.
The caller supplies a closed standalone snapshot. No filesystem is consulted. -/
@[no_expose] def run (interp : Integrity.Interpretation) (source : Bytes) (p : RawProgram) :
    Except Failure (Success interp source) := do
  if p.size != 4 && p.size != 5 then throw .program
  let s ← core p .initial (.init (p.size - 1))
  let mut s ← core p s (.goto 1)
  let reg := p.size - 4
  if reg == 1 then
    let some raw := p[s.pc]? | throw .program
    let .text literal := raw.p4 | throw .program
    s ← core p s (.string8 literal reg)
  let some raw := p[s.pc]? | throw .program
  if raw != { opcode := .name "Vacuum", p2 := Int.ofNat reg } then throw .program
  match hd : Vacuum.decodeSupported source with
  | .error e => throw (.rebuild e)
  | .ok db =>
    if ha : aliases interp db = true then
      let effect ← vacuum interp source reg s
      let last ← core p s.advance (.halt 0)
      if hh : last.halted = some 0 then
        return ⟨last, hh, ⟨db, hd, ha⟩, effect⟩
      else throw .state
    else throw .schema

end Silmaril.Formats.Sqlite.Vdbe.Snapshot
