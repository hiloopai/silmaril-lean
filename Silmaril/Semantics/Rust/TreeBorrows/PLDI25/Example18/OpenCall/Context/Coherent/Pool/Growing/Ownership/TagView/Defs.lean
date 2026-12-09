module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView

open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

/-- The unit-payload instance of the frozen tag-kind map. -/
inductive Kind where
  | localTag
  | reserved
  | active
  | publicTag
  deriving DecidableEq

def Kind.fraction : Kind → DFrac
  | .publicTag => .discard
  | _ => .own 1

abbrev KindMap (V : Type) := Std.ExtTreeMap Sparse.NumericTag V compare
abbrev Table := KindMap Kind

abbrev Resource (GF : BundledGFunctors) := GhostMapG GF Sparse.NumericTag Kind KindMap

/-- The nonlocal precondition in the frozen `bor_state_pre`, after finding
the item in its allocation. An initialized Disabled item has lost control. -/
def Live (item : Sparse.Item) (off : Int) : Prop :=
  (item.effective off).init = .initialized → (item.effective off).permission ≠ .disabled

/-- The `tk_pub` ownership clause in `bor_state_own_on`, using the Lean
access relation oriented from the observing path to the item being tested. -/
def PublicOwn (tree : Sparse.Tree) (item : Sparse.Item) (off : Int) : Prop :=
  item.effective off = ⟨.initialized, .frozen⟩ ∧
    ∀ other ∈ tree,
      match accessRelation other.info.path item.info.path with
      | .self => True
      | .ancestor _ | .cousin => (other.effective off).permission ≠ .active
      | .descendant _ => (other.effective off).permission ≠ .disabled

/-- The public case of `loc_controlled`. A represented public scalar need only
agree with physical memory while the tag still meets its precondition. The
membership formulation uses the unique numeric item of a well-formed block. -/
def PublicControl (state : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  ∀ tree, state.blocks loc.1 = some tree → ∀ item ∈ tree, item.info.tag = tag →
    Live item loc.2 → PublicOwn tree item loc.2 ∧ state.heap loc = some value

/-- The unconditional local case of `loc_controlled`. -/
def LocalControl (state : Sparse.State) (loc : Location) (tag : Sparse.NumericTag)
    (value : Sparse.Scalar) : Prop :=
  state.heap loc = some value ∧ ∃ tree item, state.blocks loc.1 = some tree ∧
    item ∈ tree ∧ item.info.tag = tag ∧ item.effective loc.2 = ⟨.initialized, .active⟩ ∧
    item.info.protector = none ∧ ∀ other ∈ tree, other.info.tag = tag

/-- Read a represented byte from the tag/block map and its offset map. -/
def viewByte (heap : HeapView.Map) (tag : Sparse.NumericTag) (loc : Location) :
    Option Sparse.Scalar :=
  (get? heap (tag, loc.1)).bind (fun offsets => get? offsets loc.2)

/-- The public part of a tag-indexed heap-view interpretation. Several
distinct tags can represent the same block and offset. -/
structure PublicProjects (tags : Table) (heap : HeapView.Map) (state : Sparse.State) : Prop where
  kind {tag : Sparse.NumericTag} {block : Block} {bytes : HeapView.Contents} :
    get? heap (tag, block) = some bytes → get? tags tag = some .publicTag
  oneBlock {tag : Sparse.NumericTag} {first second : Block} {xs ys : HeapView.Contents} :
    get? heap (tag, first) = some xs → get? heap (tag, second) = some ys → first = second
  control {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar} :
    viewByte heap tag loc = some value → PublicControl state loc tag value

/-- The public projection of the paired tag interpretation. Freshness is
checked for the entire kind table, including tags with no represented byte. -/
structure PublicInterpretation (tags : Table) (targetMap sourceMap : HeapView.Map)
    (t s : Sparse.State) : Prop where
  fresh {tag : Sparse.NumericTag} {kind : Kind} :
    get? tags tag = some kind → tag < t.nextTag ∧ tag < s.nextTag
  target : PublicProjects tags targetMap t
  source : PublicProjects tags sourceMap s
  domains (tag : Sparse.NumericTag) (loc : Location) :
    (viewByte targetMap tag loc).isSome = (viewByte sourceMap tag loc).isSome

variable {GF : BundledGFunctors} [Resource GF]

local bi (IProp GF)

/-- Full authority for the discrete tag kinds. -/
def Authority (name : GName) (kinds : Table) : IProp GF :=
  ghost_map_auth name (.own 1) kinds

/-- Public tags have a persistent fragment. Every private kind takes the entire
fragment at its tag. The fraction is fixed by the kind. -/
def Fragment (name : GName) (tag : Sparse.NumericTag) (kind : Kind) : IProp GF :=
  ghost_map_elem name kind.fraction tag kind

instance public_persistent (name : GName) (tag : Sparse.NumericTag) :
    Iris.BI.Persistent (Fragment (GF := GF) name tag .publicTag) := by
  unfold Fragment Kind.fraction
  infer_instance

/-- Separate names and authorities for tag kinds and the two public heap views.
The views agree on represented locations for each tag. -/
def PublicViews [HeapView.Resource GF] (tagName targetName sourceName : GName)
    (tags : Table) (target source : HeapView.Map) (t s : Sparse.State) : IProp GF :=
  iprop(⌜PublicInterpretation tags target source t s⌝ ∗
    Authority tagName tags ∗ ghost_map_auth targetName (.own 1) target ∗
    ghost_map_auth sourceName (.own 1) source)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
