module

public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Defs

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.TwoRoot

open BTree.Wire.Tree (Limits)

inductive PrepareStop where
  | input (why : Stop)
  | layout (why : Error)
  | maps (why : WholePlan.Failure)
  | output (why : Stop)
  deriving Repr

structure Candidate (source : Bytes) (limits : Limits) (into? : Option String) where
  before : Certificate source limits .source
  certified : certify source limits .source = .ok before
  bytes : Bytes
  generated : ∃ framed mapped,
    framePlan before.db (WholePlan.targetHeader before.db .incremental before.db.image.header.pageSize) = .ok framed ∧
    WholePlan.populateMaps framed limits = .ok mapped ∧
    bytes = InPlace.advanceCounter before.db.image.header.changeCounter mapped
  checked : Replay before bytes into?
  replayed : replay before bytes into? = .ok checked

/-- Only the final, independently replayed bytes can leave this pure builder. -/
def prepare (source : Bytes) (limits : Limits) (into? : Option String) :
    Except PrepareStop (Candidate source limits into?) := do
  if into?.isSome then throw (.input .into)
  match hv : certify source limits .source with
  | .error e => throw (.input e)
  | .ok before =>
    let db := before.db
    match hf : framePlan db (WholePlan.targetHeader db .incremental db.image.header.pageSize) with
    | .error e => throw (.layout e)
    | .ok framed =>
      match hm : WholePlan.populateMaps framed limits with
      | .error e => throw (.maps e)
      | .ok mapped =>
        let bytes := InPlace.advanceCounter db.image.header.changeCounter mapped
        match hr : replay before bytes into? with
        | .error e => throw (.output e)
        | .ok c => return ⟨before, hv, bytes, ⟨framed, mapped, hf, hm, rfl⟩, c, hr⟩

end Silmaril.Formats.Sqlite.Vacuum.TwoRoot
