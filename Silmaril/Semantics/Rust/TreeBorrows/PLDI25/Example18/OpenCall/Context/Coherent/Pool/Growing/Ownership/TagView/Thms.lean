module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Resource
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Bridge

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView

open OpenCall (Program ScalarRel seq overwrite)
open Ownership.Dynamic (Plan WithPlans)
open Entry.Interleaved.FinitePools
open ProtectedWrite (write)
open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

section Tags

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {kinds : Table} {tag : Sparse.NumericTag} {kind next : Kind}

local bi (IProp GF)

/-- Read the exact authoritative kind while retaining authority and fragment. -/
theorem lookup :
    ⊢ Authority (GF := GF) name kinds ∗ Fragment name tag kind -∗
      ⌜get? kinds tag = some kind⌝ ∗ Authority name kinds ∗ Fragment name tag kind :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.lookup

/-- Two fragments at one tag can coexist only for the public kind. -/
theorem compatible_same_tag {other : Kind} :
    ⊢ Fragment (GF := GF) name tag kind -∗ Fragment name tag other -∗
      ⌜kind = .publicTag ∧ other = .publicTag⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.compatible_same_tag

/-- Allocate a fragment at a fresh tag, with its fraction fixed by the kind. -/
theorem insert (missing : get? kinds tag = none) (frame : IProp GF) :
    ⊢ Authority name kinds ∗ frame ==∗
      Authority name (Iris.Std.insert kinds tag next) ∗ Fragment name tag next ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.insert missing frame

/-- Change a private kind using the full fragment and authority, framing arbitrary Iris resources. -/
theorem update (privateKind : kind ≠ .publicTag) (frame : IProp GF) :
    ⊢ Authority name kinds ∗ Fragment name tag kind ∗ frame ==∗
      Authority name (Iris.Std.insert kinds tag next) ∗ Fragment name tag next ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.update privateKind frame

end Tags

/-- A successful write at a covered offset leaves any represented public item unable to meet its precondition. -/
theorem public_invalidated {old new : Sparse.Tree} {s : Sparse.State}
    {off : Int} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    {place : Sparse.Place} (oldAt : s.blocks place.location.1 = some old)
    (controlled : PublicControl s (place.location.1, off) tag value)
    (positive : place.size ≠ 0) (covered : off ∈ place.offsets)
    (step : write old s.calls place = some new) {item : Sparse.Item}
    (member : item ∈ new) (sameTag : item.info.tag = tag) : ¬ Live item off :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.public_invalidated oldAt controlled positive covered step member sameTag

/-- Preserve conditional public control under an actual literal source store. -/
theorem public_after_store {s s' : Sparse.State} {program : Program}
    {loc watched : Location} {via tag : Sparse.NumericTag} {stored : Int}
    {value : Sparse.Scalar} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer stored])) tail) out s')
    (controlled : PublicControl s watched tag value) :
    PublicControl s' watched tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.public_after_store actual controlled

/-- The current private root certificate establishes unconditional local control. -/
theorem control_of_local_byte {view : HeapletView} {assigned : Assignment} {i : Nat}
    {s : Sparse.State} {b : Block} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (owned : LocalByte view assigned i b tag value s) : LocalControl s (b, 0) tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.control_of_local_byte owned

section PublicViews

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

variable {tagName targetName sourceName : GName}
variable {tags : Table} {mt ms : HeapView.Map} {t s s' : Sparse.State}
variable {tag : Sparse.NumericTag} {block : Block} {off : Int}
variable {bytes : HeapView.Contents} {value : Sparse.Scalar}

/-- Recover the tag kind and both physical control clauses for a represented public byte. -/
theorem public_lookup (represented : get? bytes off = some value) :
    ⊢ PublicViews (GF := GF) tagName targetName sourceName tags mt ms t s ∗
        Fragment tagName tag .publicTag ∗ ghost_map_elem sourceName .discard (tag, block) bytes -∗
      ⌜get? tags tag = some .publicTag ∧ viewByte ms tag (block, off) = some value ∧
        PublicControl s (block, off) tag value ∧
        ∃ other, viewByte mt tag (block, off) = some other ∧ PublicControl t (block, off) tag other⌝ ∗
      PublicViews tagName targetName sourceName tags mt ms t s ∗
        Fragment tagName tag .publicTag ∗ ghost_map_elem sourceName .discard (tag, block) bytes :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.public_lookup represented

/-- An actual source store restores both public ghost views with all fragments framed. -/
theorem public_store {program : Program} {loc : Location} {via : Sparse.NumericTag} {stored : Int}
    {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer stored])) tail) out s')
    (frame : IProp GF) :
    ⊢ PublicViews tagName targetName sourceName tags mt ms t s ∗ frame -∗
      PublicViews tagName targetName sourceName tags mt ms t s' ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.public_store actual frame

/-- Use the existing private-write bridge under an exact local tag fragment and authority. -/
theorem local_store {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {assigned : Assignment}
    {plans : List Plan} {t src t' : Example18.Pool} {i : Nat} {target source : Program}
    {tail : Plan} {spawned : List Source.Expr} {old : Sparse.Scalar}
    (held : WithPlans rel view owners assigned plans t src)
    (found : plans[i]? = some (.store block tag value tail))
    (actual : Fork.Step target t i spawned t') (frame : IProp GF) :
    let back := src.replace i (tail.thread false) (overwrite src.state (block, 0) value);
    ⊢ Authority tagName tags ∗ Fragment tagName tag .localTag ∗
      HeapView.Interpreted sourceName ms src.state ∗
      HeapView.OwnByte sourceName view assigned i block tag old src.state ∗ frame ==∗
      ⌜get? tags tag = some .localTag ∧ LocalControl back.state (block, 0) tag value ∧
        spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) src [i, i] back ∧
        WithPlans rel view owners assigned (plans.set i tail) t' back ∧
        SiblingFrame assigned i src.state back.state⌝ ∗
      Authority tagName tags ∗ Fragment tagName tag .localTag ∗
      HeapView.Interpreted sourceName (HeapView.writeByte ms block tag value) back.state ∗
      HeapView.OwnByte sourceName view assigned i block tag value back.state ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.local_store held found actual frame

end PublicViews

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
