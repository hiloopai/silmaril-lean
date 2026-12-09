module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Iris Iris.Algebra Iris.Std.PartialMap
open TagView (Live)

attribute [local instance] lexOrd

inductive AccessEnsuring where
  | strongly
  | weaklyNoChildren
  deriving DecidableEq

inductive LogicalProtector where
  | deallocable
  | ensuringAccess (kind : AccessEnsuring)
  deriving DecidableEq

abbrev Locations (V : Type) := Std.ExtTreeMap Location V compare
abbrev ProtectionMap := Locations LogicalProtector
abbrev TagMap (V : Type) := Std.ExtTreeMap Sparse.NumericTag V compare
abbrev Payload := TagMap ProtectionMap
abbrev Calls (V : Type) := Std.ExtTreeMap CallId V compare
abbrev Table := Calls Payload
abbrev Resource (GF : BundledGFunctors) := GhostMapG GF CallId Payload Calls

/-- The frozen nested tag/location lookup in the payload of one call. -/
def Ensures (payload : Payload) (tag : Sparse.NumericTag) (loc : Location) : Prop :=
  ∃ protection, get? payload tag = some protection ∧
    get? protection loc = some (.ensuringAccess .strongly)

/-- The strong case of `loc_protected_by`. The live call and strong physical
protector refer to the same call ID. Initialized permission must be enabled. -/
structure ProtectedAt (s : Sparse.State) (c : CallId) (tag : Sparse.NumericTag)
    (loc : Location) : Prop where
  live : c ∈ s.calls
  fresh : tag < s.nextTag
  item : ∃ tree writer, s.blocks loc.1 = some tree ∧
    tree.find? (fun item => item.info.tag == tag) = some writer ∧
    writer.info.protector = some ⟨c, .strong⟩ ∧ Live writer loc.2

/-- The strong ensuring-access slice of `call_set_interp`. Empty payloads
are tracked as live calls and tag ownership is unique even for an empty
location map. -/
structure Interprets (table : Table) (s : Sparse.State) : Prop where
  live {c : CallId} {payload : Payload} : get? table c = some payload → c ∈ s.calls
  fresh {c : CallId} {payload : Payload} {tag : Sparse.NumericTag} {entries : ProtectionMap} :
    get? table c = some payload → get? payload tag = some entries → tag < s.nextTag
  entries {c : CallId} {payload : Payload} {tag : Sparse.NumericTag}
      {locations : ProtectionMap} {loc : Location} {kind : LogicalProtector} :
    get? table c = some payload → get? payload tag = some locations →
    get? locations loc = some kind → kind = .ensuringAccess .strongly ∧ ProtectedAt s c tag loc
  unique {c d : CallId} {p q : Payload} {tag : Sparse.NumericTag} {xs ys : ProtectionMap} :
    get? table c = some p → get? table d = some q →
    get? p tag = some xs → get? q tag = some ys → c = d

/-- The actual one-byte write rejects an initialized foreign item with an
active protector. This condition rules out that one runtime blocker. -/
def ForeignClear (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag) : Prop :=
  ∀ {tree writer other}, s.blocks loc.1 = some tree →
    tree.find? (fun item => item.info.tag == tag) = some writer →
    other ∈ tree → (accessRelation other.info.path writer.info.path).isLocal = false →
    (other.effective loc.2).init = .lazy ∨ protectorActive s.calls other.info.protector = false

/-- Guard agreement is local to protectors appearing in the written block.
Extra live calls may occur in either state. -/
def SelectedGuardsAgree (t s : Sparse.State) (block : Block) : Prop :=
  ∀ {tree item}, s.blocks block = some tree → item ∈ tree →
    protectorActive t.calls item.info.protector = protectorActive s.calls item.info.protector

/-- After activation the selected byte can use the unique Active heaplet
case of `StateRel`. All prior private locations retain their witnesses. -/
def activatedView (view : HeapletView) (tag : Tag) (loc : Location) : HeapletView :=
  { view with uniqueActiveAt := fun other l =>
      view.uniqueActiveAt other l ∨ (other = tag ∧ l = loc) }

variable {GF : BundledGFunctors} [Resource GF]

local bi (IProp GF)

/-- The call map is a single ghost-map authority. -/
def Authority (name : GName) (table : Table) : IProp GF :=
  ghost_map_auth name (.own 1) table

/-- Full ownership of the entire payload of one call, as in `c @@ M`. -/
def Fragment (name : GName) (c : CallId) (payload : Payload) : IProp GF :=
  ghost_map_elem name (.own 1) c payload

/-- The same authoritative call map is interpreted in the two physical states. -/
def World (name : GName) (table : Table) (t s : Sparse.State) : IProp GF :=
  iprop(⌜Interprets table t ∧ Interprets table s⌝ ∗ Authority name table)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
