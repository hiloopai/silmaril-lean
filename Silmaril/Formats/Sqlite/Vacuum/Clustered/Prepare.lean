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
structure Candidate (source : Bytes) (limits : Limits) (into? : Option String)
    (rule : HeightRule := .three) (pages : PageSizeRule rule := .fixed512 rule)
    (catalog : CatalogRule rule := .fixed) where
  before : Verified source limits
  verified : verify source limits = .ok before
  bytes : Bytes
  generated : ∃ framed mapped,
    framePlan (catalog.plan before) (WholePlan.targetHeader before.db .incremental before.db.image.header.pageSize) = .ok framed ∧
    WholePlan.populateMaps framed limits = .ok mapped ∧
    bytes = InPlace.advanceCounter before.db.image.header.changeCounter mapped
  checked : Replay before bytes into? rule (pages.size before.db.image.header) catalog
  replayed : replayCatalog catalog pages before bytes into? = .ok checked

/-- In-place NONE → INCREMENTAL without resize. Refuse inputs outside the
profile before allocation. Output must pass replay under the same rule, even if
packing changes the tree height. No intermediate image is a candidate. -/
def prepareCatalog {rule : HeightRule} (catalog : CatalogRule rule) (pages : PageSizeRule rule)
    (source : Bytes) (limits : Limits) (into? : Option String) :
    Except PrepareFailure (Candidate source limits into? rule pages catalog) := do
  if into?.isSome then throw (.input .into)
  match hv : verify source limits with
  | .error e => throw (.input e)
  | .ok before =>
    let db := before.db
    unless Profile before .off (catalog.root before) rule (pages.size db.image.header) catalog.key do
      throw (.input .profile)
    match hf : framePlan (catalog.plan before) (WholePlan.targetHeader db .incremental db.image.header.pageSize) with
    | .error e => throw (.layout e)
    | .ok framed =>
      match hm : WholePlan.populateMaps framed limits with
      | .error e => throw (.maps e)
      | .ok mapped =>
        let bytes := InPlace.advanceCounter db.image.header.changeCounter mapped
        match hr : replayCatalog catalog pages before bytes into? with
        | .error e => throw (.output e)
        | .ok c => return ⟨before, hv, bytes, ⟨framed, mapped, hf, hm, rfl⟩, c, hr⟩

/-- Original key 1 and source root 2. -/
def prepareSized {rule : HeightRule} (pages : PageSizeRule rule) (source : Bytes)
    (limits : Limits) (into? : Option String) :
    Except PrepareFailure (Candidate source limits into? rule pages) :=
  prepareCatalog .fixed pages source limits into?

/-- Original 512-byte entry point for either height rule. -/
def prepareWith (rule : HeightRule) (source : Bytes) (limits : Limits) (into? : Option String) :
    Except PrepareFailure (Candidate source limits into? rule) :=
  prepareSized (.fixed512 rule) source limits into?

/-- Original three-level entry point. -/
def prepare (source : Bytes) (limits : Limits) (into? : Option String) :
    Except PrepareFailure (Candidate source limits into?) :=
  prepareWith .three source limits into?

end Silmaril.Formats.Sqlite.Vacuum.Clustered
