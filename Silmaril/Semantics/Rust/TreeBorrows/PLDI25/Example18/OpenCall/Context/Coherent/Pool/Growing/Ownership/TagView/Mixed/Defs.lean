module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open Iris Iris.Algebra Iris.Std.PartialMap
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView (Contents)
open ProtectedWrite (WriteShape)

attribute [local instance] lexOrd

/-- The physically Active, live-protected case of the frozen unique ownership
clause. The ancestor permission used by `WriteShape` is the one supplied by
state well-formedness in the frozen protected store proof. -/
def ActiveControl (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  s.heap loc = some value ∧ ∃ tree writer,
    s.blocks loc.1 = some tree ∧
    tree.find? (fun item => item.info.tag == tag) = some writer ∧
    protectorActive s.calls writer.info.protector = true ∧
    WriteShape s.calls (tree.map (Sparse.Item.project loc.2)) writer.info.path

/-- The protected Reserved case with a physically unconflicted writer and
Active ancestors. Frozen cousins may still be initialized at this byte. -/
def ReservedShape (tree : Tree) (via : Tag) : Prop :=
  ∀ n ∈ tree,
    match accessRelation n.tag via with
    | .self => n.perm = ⟨.initialized, .reserved false⟩
    | .descendant _ => n.perm = ⟨.initialized, .active⟩
    | .ancestor true => n.perm.permission = .disabled
    | .ancestor false => True
    | .cousin => n.perm.init = .lazy ∨ n.perm.permission ≠ .active

/-- The represented Reserved writer is initialized and has a live physical protector. -/
def ReservedControl (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  s.heap loc = some value ∧ ∃ tree writer,
    s.blocks loc.1 = some tree ∧
    tree.find? (fun item => item.info.tag == tag) = some writer ∧
    protectorActive s.calls writer.info.protector = true ∧
    ReservedShape (tree.map (Sparse.Item.project loc.2)) writer.info.path

/-- The frozen local case with its singleton tree made explicit. -/
def LocalRootControl (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  s.heap loc = some value ∧ ∃ writer, s.blocks loc.1 = some [writer] ∧
    writer.info.tag = tag ∧ writer.info.protector = none ∧
    writer.effective loc.2 = ⟨.initialized, .active⟩

def Control (kind : Kind) (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar)
    (reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop := ReservedControl) : Prop :=
  match kind with
  | .localTag => LocalRootControl s loc tag value
  | .active => ActiveControl s loc tag value
  | .publicTag => PublicControl s loc tag value
  | .reserved => reservedAt s loc tag value

/-- One paired interpretation for local roots, protected Reserved and Active
unique views, and public views. The same source map represents all kinds. -/
structure Projects (tags : Table) (heap : HeapView.Map) (state : Sparse.State)
    (reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop := ReservedControl) : Prop where
  kind {tag : Sparse.NumericTag} {block : Block} {bytes : Contents} :
    get? heap (tag, block) = some bytes →
    ∃ kind, get? tags tag = some kind ∧ (kind = .localTag → bytes ≠ ∅)
  oneBlock {tag : Sparse.NumericTag} {first second : Block} {xs ys : Contents} :
    get? heap (tag, first) = some xs → get? heap (tag, second) = some ys → first = second
  control {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar} {kind : Kind} :
    get? tags tag = some kind → viewByte heap tag loc = some value → Control kind state loc tag value reservedAt

structure Interpretation (tags : Table) (mt ms : HeapView.Map) (t s : Sparse.State)
    (reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop := ReservedControl) : Prop where
  fresh {tag : Sparse.NumericTag} {kind : Kind} :
    get? tags tag = some kind → tag < t.nextTag ∧ tag < s.nextTag
  target : Projects tags mt t reservedAt
  source : Projects tags ms s reservedAt
  domains (tag : Sparse.NumericTag) (loc : Location) :
    (viewByte mt tag loc).isSome = (viewByte ms tag loc).isSome

/-- Other private heaplets are on different blocks. Public entries on the
selected block can overlap the written byte. -/
def PrivateSeparated (tags : Table) (heap : HeapView.Map) (tag : Sparse.NumericTag)
    (block : Block) : Prop :=
  ∀ {other : Sparse.NumericTag} {bytes : Contents}, other ≠ tag →
    get? heap (other, block) = some bytes → get? tags other = some .publicTag

def byteAt (off : Int) (value : Sparse.Scalar) : Contents :=
  Iris.Std.insert (∅ : Contents) off value

def writeByte (heap : HeapView.Map) (tag : Sparse.NumericTag) (loc : Location)
    (value : Sparse.Scalar) : HeapView.Map :=
  Iris.Std.insert heap (tag, loc.1) (byteAt loc.2 value)

/-- The kind update changes only the selected writer. -/
def activateKind (tags : Table) (tag : Sparse.NumericTag) : Table :=
  Iris.Std.insert tags tag .active

/-- Each represented public item at this address is initialized Disabled in
the supplied physical state. -/
def PublicAliasesDisabled (tags : Table) (heap : HeapView.Map) (loc : Location)
    (s : Sparse.State) : Prop :=
  ∀ {other value tree item}, get? tags other = some .publicTag →
    viewByte heap other loc = some value → s.blocks loc.1 = some tree →
    item ∈ tree → item.info.tag = other → item.effective loc.2 = ⟨.initialized, .disabled⟩

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Tag authority and the two heap authorities, each at its original name. -/
def Views (tagName targetName sourceName : GName) (tags : Table) (mt ms : HeapView.Map)
    (t s : Sparse.State)
    (reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop := ReservedControl) : IProp GF :=
  iprop(⌜Interpretation tags mt ms t s reservedAt⌝ ∗ Authority tagName tags ∗
    ghost_map_auth targetName (.own 1) mt ∗ ghost_map_auth sourceName (.own 1) ms)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
