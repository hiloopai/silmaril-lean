module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Actual two-byte copies across different Reserved entries. The source
returns poison at the first byte and the second allocation is framed. -/
theorem copy_two_bytes :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0) ∗
      ⌜(state true).blocks 1 ≠ (state false).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state false) (.val (value false))
          (state false) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state true) (.val (value true))
          (state true) []⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.copy_two_bytes

/-- The root read freezes the target child at offset zero. The represented
public views at offsets one and two retain control. A separate public
observation and the private local heaplet both survive. -/
theorem copy_freezes_child :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps
        (freezeState false .frozen) (freezeState true .frozen) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      ghost_map_elem names.borrow.target .discard (1, 1) freezeBytes ∗
      TagView.Fragment names.borrow.tags 3 .localTag ∗
      ghost_map_elem names.borrow.target (.own 1) (3, 3) (privateBytes false) ∗
      ghost_map_elem names.borrow.source (.own 1) (3, 3) (privateBytes true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen)
        (freezeState true .frozen) (2, 0) ∗
      ⌜(freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState false .active) (.val (value false)) (freezeState false .frozen) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState true .frozen) (.val (value true)) (freezeState true .frozen) [] ∧
        TagView.PublicControl (freezeState false .frozen) (1, 1) 1 (.integer 12) ∧
        TagView.PublicControl (freezeState false .frozen) (1, 2) 1 (.integer 25) ∧
        TagView.Mixed.LocalRootControl (freezeState false .frozen) (3, 0) 3 (privateValue false) ∧
        TagView.Mixed.LocalRootControl (freezeState true .frozen) (3, 0) 3 (privateValue true) ∧
        Source.StateWF (freezeState false .frozen) ∧ Source.StateWF (freezeState true .frozen)⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.copy_freezes_child

/-- A physical public-root copy at the represented Reserved byte in the
installed prologue. The conflict preserves the live read slice and the
strong call entry. It invalidates the activation-ready interpretation. -/
theorem copy_conflicts_represented_reserved :
    get? Guarded.EmptyMain.protectedTags Guarded.EmptyMain.rootTag = some .publicTag ∧
    get? Guarded.EmptyMain.protectedTags Guarded.EmptyMain.writerTag = some .reserved ∧
    TagView.viewByte Guarded.EmptyMain.views Guarded.EmptyMain.writerTag Guarded.EmptyMain.address = some .poison ∧
    TagView.Mixed.Interpretation Guarded.EmptyMain.protectedTags Guarded.EmptyMain.views
      Guarded.EmptyMain.views Guarded.EmptyMain.protectedState Guarded.EmptyMain.protectedState ∧
    (¬ (heapletProjection Guarded.EmptyMain.protectedState.blocks.layout Guarded.EmptyMain.protectedTags
      Guarded.EmptyMain.views).privateAt
      (callProjection Guarded.EmptyMain.protectedState.blocks.layout Guarded.EmptyMain.calls)
      Guarded.EmptyMain.address) ∧
    ∃ next,
      Source.PrimStep Source.CopyBindHead
        (.copy (.place ⟨Guarded.EmptyMain.address, Guarded.EmptyMain.rootTag, 1⟩))
        Guarded.EmptyMain.protectedState (.val [.poison]) next [] ∧
      Source.StateWF Guarded.EmptyMain.protectedState ∧ Source.StateWF next ∧
      CallResource.Interprets Guarded.EmptyMain.calls next ∧
      (∃ tree writer, next.blocks Guarded.EmptyMain.address.1 = some tree ∧
        tree.find? (fun item => item.info.tag == Guarded.EmptyMain.writerTag) = some writer ∧
        writer.effective Guarded.EmptyMain.address.2 = ⟨.initialized, .reserved true⟩) ∧
      ReadReservedControl next Guarded.EmptyMain.address Guarded.EmptyMain.writerTag .poison ∧
      ¬ TagView.Mixed.ReservedControl next Guarded.EmptyMain.address Guarded.EmptyMain.writerTag .poison :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.copy_conflicts_represented_reserved

/-- Match the actual foreign read with unequal conflict bits at input.
The strong ensuring-access token is carried through the read as the frame. -/
theorem match_conflicts_represented_reserved :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps conflictedState conflictedState ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls Guarded.EmptyMain.protector Guarded.EmptyMain.payload ∗
      ⌜Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          Guarded.EmptyMain.protectedState (.val [.poison]) conflictedState [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          conflictedState (.val [.poison]) conflictedState [] ∧
        Source.StateWF conflictedState ∧ Source.StateWF conflictedState ∧
        CallResource.ProtectedAt conflictedState Guarded.EmptyMain.protector Guarded.EmptyMain.writerTag Guarded.EmptyMain.address ∧
        ReadReservedControl conflictedState Guarded.EmptyMain.address Guarded.EmptyMain.writerTag .poison ∧
        conflictedWriter.effective Guarded.EmptyMain.address.2 = ⟨.initialized, .reserved true⟩⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.match_conflicts_represented_reserved

/-- Both actual copies conflict the live reservation, including the source.
The strong call fragment passes through the matcher as the linear frame. -/
theorem match_changes_represented_source :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps conflictedState conflictedState ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls Guarded.EmptyMain.protector Guarded.EmptyMain.payload ∗
      ⌜Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          Guarded.EmptyMain.protectedState (.val [.poison]) conflictedState [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          Guarded.EmptyMain.protectedState (.val [.poison]) conflictedState [] ∧
        conflictedState.blocks Guarded.EmptyMain.address.1 ≠
          Guarded.EmptyMain.protectedState.blocks Guarded.EmptyMain.address.1 ∧
        Source.StateWF conflictedState ∧ Source.StateWF conflictedState ∧
        CallResource.ProtectedAt conflictedState Guarded.EmptyMain.protector Guarded.EmptyMain.writerTag Guarded.EmptyMain.address ∧
        ReadReservedControl conflictedState Guarded.EmptyMain.address Guarded.EmptyMain.writerTag .poison ∧
        conflictedWriter.effective Guarded.EmptyMain.address.2 = ⟨.initialized, .reserved true⟩⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.match_changes_represented_source

/-- Equal paths and the directional permissions alone allow a target
live descendant to reject the foreign read below a Disabled ancestor. -/
theorem related_read_without_protected_parents :
    ∃ source target : Tree,
      ProtectedWrite.TreeEqual [0] .forwards source target ∧
      (source.applyAccess [0] [0] .read).isSome = true ∧
      target.applyAccess [0] [0] .read = none :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.related_read_without_protected_parents

/-- A scheduled copy changes the protected reservation underneath a named let.
The next selection binds the actual result, with the parked slot and live
call fragment still present. -/
theorem contextual_copy :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps copyDone.state copyDone.state ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls
        Guarded.EmptyMain.protector Guarded.EmptyMain.payload ∗
      ⌜Concurrent.PoolSafe (Activation.Step (Program.denote ∅)) copyStart ∧
        Concurrent.PoolSteps (Activation.Step (Program.denote ∅)) copyStart [1, 1] copyDone ∧
        Source.StateWF copyDone.state ∧
        conflictedWriter.effective Guarded.EmptyMain.address.2 = ⟨.initialized, .reserved true⟩ ∧
        copyDone.threads[1]? = some (.inr (.val [.poison])) ∧
        copyDone.threads[0]? = copyStart.threads[0]?⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.contextual_copy

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
