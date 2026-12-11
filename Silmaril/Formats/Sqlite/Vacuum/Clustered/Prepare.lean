module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs

/-! Pure candidate generation for the fixed clustered replay profile. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Clustered

open BTree.Wire.Tree (Limits)

inductive PrepareFailure where
  | input (why : Failure)
  | layout (why : Error)
  | maps (why : WholePlan.Failure)
  | output (why : Failure)
  deriving Repr

/-- Both the construction and the independent replay refer to these exact bytes. -/
structure Candidate (source : Bytes) (limits : Limits) (into? : Option String) where
  before : Verified source limits
  verified : verify source limits = .ok before
  bytes : Bytes
  generated : ∃ framed mapped,
    framePlan before.db (WholePlan.targetHeader before.db .incremental) = .ok framed ∧
    WholePlan.populateMaps framed limits = .ok mapped ∧
    bytes = InPlace.advanceCounter before.db.image.header.changeCounter mapped
  checked : Replay before bytes into?
  replayed : replay before bytes into? = .ok checked

/-- In-place NONE → INCREMENTAL without resize. Refuse inputs outside the
profile before allocation. Output must pass the original replay, even if
packing changes the tree height. No intermediate image is a candidate. -/
def prepare (source : Bytes) (limits : Limits) (into? : Option String) :
    Except PrepareFailure (Candidate source limits into?) := do
  if into?.isSome then throw (.input .into)
  match hv : verify source limits with
  | .error e => throw (.input e)
  | .ok before =>
    unless Profile before .off 2 do throw (.input .profile)
    let db := before.db
    match hf : framePlan db (WholePlan.targetHeader db .incremental) with
    | .error e => throw (.layout e)
    | .ok framed =>
      match hm : WholePlan.populateMaps framed limits with
      | .error e => throw (.maps e)
      | .ok mapped =>
        let bytes := InPlace.advanceCounter db.image.header.changeCounter mapped
        match hr : replay before bytes into? with
        | .error e => throw (.output e)
        | .ok c => return ⟨before, hv, bytes, ⟨framed, mapped, hf, hm, rfl⟩, c, hr⟩

end Silmaril.Formats.Sqlite.Vacuum.Clustered
