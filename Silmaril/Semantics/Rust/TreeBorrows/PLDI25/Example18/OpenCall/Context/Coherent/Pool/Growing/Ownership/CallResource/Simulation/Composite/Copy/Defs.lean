module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI

/-- Every selected item already contains the exact explicit entry that a successful
read would write. Tag presence is checked separately by the physical read. -/
def Materialized (p : Sparse.Place) (calls : List CallId) (tree : Sparse.Tree) : Prop :=
  ∀ item ∈ tree, ∀ off ∈ p.offsets, ∃ entry,
    item.entries off = some entry ∧
      item.readAt calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some entry

/-- The footprint contains only public observations at the existing projections. -/
def PublicRange (maps : Maps) (s : Sparse.State) (p : Sparse.Place) : Prop :=
  ∀ loc ∈ p.locations, ¬ (heapletProjection s.blocks.layout maps.tags maps.target).privateAt
    (callProjection s.blocks.layout maps.calls) loc

/-- The witness-independent permission cases admitted by stable read transport.
The directional alternatives with different permissions require a local read.
An inactive Reserved pair can also admit a foreign read. -/
inductive ReadEntry (rel : Relation) (liveProt : Bool) : LazyPermission → LazyPermission → Prop where
  | same (entry : LazyPermission) : ReadEntry rel liveProt entry entry
  | inactiveReserved (init : InitStatus) (a b : Bool) (dead : liveProt = false) :
      ReadEntry rel liveProt ⟨init, .reserved a⟩ ⟨init, .reserved b⟩
  | localDirectional (init : InitStatus) {a b : Permission}
      (isLocal : rel.isLocal = true) (related : ProtectedWrite.OneSidedSim liveProt a b) :
      ReadEntry rel liveProt ⟨init, a⟩ ⟨init, b⟩

/-- At the covered offsets, each matching tag has an explicit target entry
and falls in the stable read cases. Layout and tag presence come separately
from the world's directional block relation. -/
def ReadEntries (p : Sparse.Place) (calls : List CallId) (source target : Sparse.Tree) : Prop :=
  ∀ a ∈ source, ∀ b ∈ target, a.info.path = b.info.path → ∀ off ∈ p.offsets,
    ∃ physical, b.entries off = some physical ∧
      ReadEntry (accessRelation a.info.path (Sparse.tagPath (source.map Sparse.Item.info) p.tag))
        (protectorActive calls a.info.protector) (a.effective off) physical

/-- Stable pairs and the two directional pairs that converge on a foreign read.
The conflict arm requires the Reserved read interpretation at the world boundary. -/
inductive UpdatingEntry (rel : Relation) (liveProt : Bool) :
    LazyPermission → LazyPermission → (allowConflict : Bool := false) → Prop where
  | stable {a b : LazyPermission} {allowConflict : Bool} :
      ReadEntry rel liveProt a b → UpdatingEntry rel liveProt a b allowConflict
  | freeze {allowConflict : Bool} (foreign : rel.isLocal = false) (inactive : liveProt = false) :
      UpdatingEntry rel liveProt ⟨.initialized, .frozen⟩ ⟨.initialized, .active⟩ allowConflict
  | conflict (foreign : rel.isLocal = false) (active : liveProt = true) :
      UpdatingEntry rel liveProt ⟨.initialized, .reserved true⟩ ⟨.initialized, .reserved false⟩ true

/-- Each covered pair admits the stable or freezing cases, with the live
foreign Reserved conflict case explicitly enabled for the read interpretation. -/
def UpdatingEntries (p : Sparse.Place) (calls : List CallId) (source target : Sparse.Tree)
    (allowConflict : Bool := false) : Prop :=
  ∀ a ∈ source, ∀ b ∈ target, a.info.path = b.info.path → ∀ off ∈ p.offsets,
    ∃ old, b.entries off = some old ∧
      UpdatingEntry (accessRelation a.info.path (Sparse.tagPath (source.map Sparse.Item.info) p.tag))
        (protectorActive calls a.info.protector) (a.effective off) old allowConflict

/-- The changed allocation carries no represented target view byte or
strong-call location. Entries at other blocks may remain represented. -/
structure ReadFrame (maps : Maps) (block : Block) : Prop where
  views : ∀ tag loc, loc.1 = block → TagView.viewByte maps.target tag loc = none
  calls : ∀ {c payload tag locations loc kind}, Iris.Std.PartialMap.get? maps.calls c = some payload →
    Iris.Std.PartialMap.get? payload tag = some locations →
    Iris.Std.PartialMap.get? locations loc = some kind → loc.1 ≠ block

/-- Represented target views and strong call locations lie outside the
physical read range. They may occupy other offsets of the selected block. -/
structure ReadRangeFrame (maps : Maps) (p : Sparse.Place) : Prop where
  views : ∀ tag loc, loc ∈ p.locations → TagView.viewByte maps.target tag loc = none
  calls : ∀ {c payload tag locations loc kind}, Iris.Std.PartialMap.get? maps.calls c = some payload →
    Iris.Std.PartialMap.get? payload tag = some locations →
    Iris.Std.PartialMap.get? locations loc = some kind → loc ∉ p.locations

/-- Only public views may intersect the read. The public-control proof
needs Active to imply initialized at each such offset of the old tree. -/
structure ReadPublicControl (maps : Maps) (t : Sparse.State) (p : Sparse.Place) : Prop where
  touched : ∀ {tag loc value kind}, Iris.Std.PartialMap.get? maps.tags tag = some kind →
    TagView.viewByte maps.target tag loc = some value → loc ∈ p.locations →
    kind = .publicTag ∧ ∀ tree, t.blocks loc.1 = some tree → ∀ item ∈ tree,
      (item.effective loc.2).WellFormed

/-- The remaining control conditions for the public-view copy rule.
Reserved views cannot overlap the range, and a represented read offset
must satisfy Active-implies-initialized in the old tree. -/
structure ReadViewSupport (maps : Maps) (t : Sparse.State) (p : Sparse.Place) : Prop where
  reserved : ∀ {tag loc}, Iris.Std.PartialMap.get? maps.tags tag = some .reserved →
    loc ∈ p.locations → TagView.viewByte maps.target tag loc = none
  initialized : ∀ {tag loc value}, TagView.viewByte maps.target tag loc = some value →
    loc ∈ p.locations → ∀ tree, t.blocks loc.1 = some tree → ∀ item ∈ tree,
      (item.effective loc.2).WellFormed

/-- The live Reserved slice of `logical_state.v:bor_state_post_unq`.
A foreign read can conflict a protected reservation or freeze its ancestors. -/
def ReadReservedShape (tree : Tree) (via : Tag) : Prop :=
  ∀ n ∈ tree,
    match accessRelation n.tag via with
    | .self => ∃ conflicted, n.perm = ⟨.initialized, .reserved conflicted⟩
    | .descendant _ => n.perm.permission ≠ .disabled
    | .ancestor true => n.perm.permission = .disabled
    | .ancestor false => True
    | .cousin => n.perm.init = .lazy ∨ n.perm.permission ≠ .active

/-- Physical read control for a live Reserved view. The activation-ready
`TagView.Mixed.ReservedControl` additionally requires unconflicted Reserved
and Active ancestors. -/
def ReadReservedControl (t : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  t.heap loc = some value ∧ ∃ tree writer,
    t.blocks loc.1 = some tree ∧
    tree.find? (fun item => item.info.tag == tag) = some writer ∧
    protectorActive t.calls writer.info.protector = true ∧
    ReadReservedShape (tree.map (Sparse.Item.project loc.2)) writer.info.path

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]

local bi (IProp GF)

section
variable [HeapView.Resource GF] [CallResource.Resource GF] [CallResource.Simulation.Program.Resource GF]
  [Taint.Resource GF]

/-- The same public-heap composite in read mode. Only its Reserved clause
changes. The call, tag and heap authorities stay at the same names. -/
def WithReadPublicHeap (names : Names) (targetProgram sourceProgram : CallResource.Simulation.Program.Table)
    (scalar : OpenCall.ScalarRel) (maps : Maps) (t s : Sparse.State) : IProp GF :=
  WithPublicHeap names targetProgram sourceProgram scalar maps t s ReadReservedControl

end

/-- Pointwise scalar resources in physical copy order. -/
def Results (tags publicCalls : GName) : Sparse.Value → Sparse.Value → IProp GF
  | [], [] => iprop(True)
  | t :: ts, s :: ss => iprop(PublicScalar.Related tags publicCalls t s ∗ Results tags publicCalls ts ss)
  | _, _ => iprop(False)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
