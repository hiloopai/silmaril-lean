module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Resource
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq overwrite)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic (Plan WithPlans)
open Example18.Entry.Interleaved.FinitePools
open Iris Iris.Algebra Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

variable {tagName targetName sourceName : GName}
variable {tags : Table} {mt ms : HeapView.Map} {t s s' : Sparse.State}
variable {tag : Sparse.NumericTag} {block : Block} {off : Int}
variable {bytes : HeapView.Contents} {value : Sparse.Scalar}

theorem public_lookup (represented : get? bytes off = some value) :
    ⊢ PublicViews (GF := GF) tagName targetName sourceName tags mt ms t s ∗
        Fragment tagName tag .publicTag ∗ ghost_map_elem sourceName .discard (tag, block) bytes -∗
      ⌜get? tags tag = some .publicTag ∧ viewByte ms tag (block, off) = some value ∧
        PublicControl s (block, off) tag value ∧
        ∃ other, viewByte mt tag (block, off) = some other ∧ PublicControl t (block, off) tag other⌝ ∗
      PublicViews tagName targetName sourceName tags mt ms t s ∗
        Fragment tagName tag .publicTag ∗ ghost_map_elem sourceName .discard (tag, block) bytes := by
  unfold PublicViews Authority Fragment
  iintro ⟨⟨%model, tags, target, source⟩, tag, byte⟩
  icombine tags tag gives %kind
  icombine source byte gives %found
  have sourceByte : viewByte ms tag (block, off) = some value := by
    simpa [viewByte, found] using represented
  have targetByte : ∃ other, viewByte mt tag (block, off) = some other := by
    have present := model.domains tag (block, off)
    rw [sourceByte] at present
    cases h : viewByte mt tag (block, off) with
    | none => simp [h] at present
    | some v => exact ⟨v, rfl⟩
  obtain ⟨other, otherByte⟩ := targetByte
  have valid := And.intro kind (And.intro sourceByte (And.intro (model.source.control sourceByte)
    (show ∃ other, viewByte mt tag (block, off) = some other ∧ PublicControl t (block, off) tag other from
      ⟨other, otherByte, model.target.control otherByte⟩)))
  iframe tags target source tag byte %model %valid

theorem public_store {program : Program} {loc : Location} {via : Sparse.NumericTag} {stored : Int}
    {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer stored])) tail) out s')
    (frame : IProp GF) :
    ⊢ PublicViews tagName targetName sourceName tags mt ms t s ∗ frame -∗
      PublicViews tagName targetName sourceName tags mt ms t s' ∗ frame := by
  have nextTag : s'.nextTag = s.nextTag := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp actual
    rfl
  unfold PublicViews
  iintro ⟨⟨%model, tags, target, source⟩, frame⟩
  have next : PublicInterpretation tags mt ms t s' := by
    refine ⟨?_, model.target, { model.source with control := ?_ }, model.domains⟩
    · intro _ _ found
      rw [nextTag]
      exact model.fresh found
    · intro _ _ _ found
      exact public_after_store actual (model.source.control found)
  iframe tags target source frame %next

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
      HeapView.OwnByte sourceName view assigned i block tag value back.state ∗ frame := by
  intro back
  iintro ⟨tags, localTag, auth, byte, frame⟩
  ihave ⟨%kind, tags, localTag⟩ := lookup $$ [$tags $localTag]
  imod HeapView.store_step (source := source) held found actual
    iprop(Authority tagName tags ∗ Fragment tagName tag .localTag ∗ frame)
    $$ [$auth $byte $tags $localTag $frame] with ⟨%physical, auth, byte, tags, localTag, frame⟩
  imodintro
  dsimp only [back, Concurrent.Pool.replace]
  iunfold HeapView.OwnByte at byte
  icases byte with ⟨%owned, byte⟩
  iunfold HeapView.OwnByte
  iframe tags localTag auth byte frame %owned
  ipureintro
  exact ⟨kind, control_of_local_byte owned, physical⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
