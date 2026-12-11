module

public import Silmaril.Formats.Sqlite.Vacuum.Rebuild
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs

/-! # Checked candidate for an in-place rollback rebuild

This is a pure plan for the shared integrated checker's profile. The trusted
interpretation must describe the actual DDL. A plan authorizes no file I/O.
A publisher would still need an exclusive transaction on exactly these source
bytes, a durable rollback protocol, and connection/cache invalidation. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.InPlace

open Silmaril.Formats
open Integrity.Integrated (check)

inductive Failure where
  | invalid (reason : Integrity.Integrated.Failure)
  | unsupported (gap : Integrity.Integrated.Gap)
  | rebuild (reason : Error)
  deriving Repr

/-- Common obligations at a resolved output size. The caller must
independently validate the request and both images. -/
def TransitionAt (before after : Supported) (size : Nat) : Prop :=
  after.observation = before.observation ∧
  after.image.header.pageSize = size ∧
  after.image.header.reserved = before.image.header.reserved ∧
  after.image.header.schemaCookie = (before.image.header.schemaCookie + 1) % 2^32 ∧
  after.image.header.changeCounter = (before.image.header.changeCounter + 1) % 2^32 ∧
  after.image.header.versionValidFor = after.image.header.changeCounter ∧
  after.image.header.freelistCount = 0

instance (before after : Supported) (size : Nat) : Decidable (TransitionAt before after size) := by
  unfold TransitionAt
  infer_instance

/-- The same-size path preserves even implicit rowids. Exact SQLite
renumbering and pager-private version fields are outside this relation. -/
def Transition (before after : Supported) : Prop :=
  TransitionAt before after before.image.header.pageSize

instance (before after : Supported) : Decidable (Transition before after) := by
  unfold Transition
  infer_instance

structure Candidate (interp : Integrity.Interpretation) (source : Bytes) where
  bytes : Bytes
  checkedSource : check .full interp source = .pass
  checkedOutput : check .full interp bytes = .pass
  transition : ∃ before after, decodeSupported source = .ok before ∧
    decodeSupported bytes = .ok after ∧ Transition before after

def advanceCounter (counter : Nat) (bytes : Bytes) : Bytes :=
  let header := (bytes.data.extract 0 100).data.toList
  let header := writeAt 24 4 (counter + 1) (writeAt 92 4 (counter + 1) header)
  ⟨(Bytes.ofList header).data ++ bytes.data.extract 100 bytes.length⟩

/-- Neither invalid nor unsupported verdicts may produce a candidate. -/
def prepare (interp : Integrity.Interpretation) (source : Bytes) :
    Except Failure (Candidate interp source) := do
  match hs : check .full interp source with
  | .invalid why => throw (.invalid why)
  | .unsupported gap => throw (.unsupported gap)
  | .pass =>
    match hi : decodeSupported source with
    | .error err => throw (.rebuild err)
    | .ok before =>
      let draft ← (encodeSupported before).mapError Failure.rebuild
      let bytes := advanceCounter before.image.header.changeCounter draft
      match ht : check .full interp bytes with
      | .invalid why => throw (.invalid why)
      | .unsupported gap => throw (.unsupported gap)
      | .pass =>
        match ho : decodeSupported bytes with
        | .error err => throw (.rebuild err)
        | .ok after =>
          if h : Transition before after then
            return ⟨bytes, hs, ht, before, after, hi, ho, h⟩
          else throw (.rebuild .verification)

end Silmaril.Formats.Sqlite.Vacuum.InPlace
