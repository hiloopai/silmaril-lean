module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Resource
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Store
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Directional

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open ProtectorEnd (BlocksEqual)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (selected_byte)
open Iris Iris.Algebra Iris.BI ProofMode

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
variable {callName tagName targetName sourceName : GName}
variable {table : Table} {c : CallId} {payload : Payload}
variable {tags : TagView.Table} {mt ms : HeapView.Map} {t s : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag}
variable {targetOld sourceOld : Sparse.Scalar} {targetValue sourceValue : Int}
variable {targetProgram sourceProgram : Program} {targetTail sourceTail : Source.Expr}

local bi (IProp GF)

theorem activate_available (ensures : Ensures payload tag loc)
    {s' : Sparse.State}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)
      (.inl (seq (.val [.poison]) sourceTail)) s')
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World callName table t s ∗ Fragment callName c payload ∗
        Views tagName targetName sourceName tags mt ms t s ∗ TagView.Fragment tagName tag .reserved ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 targetOld) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 sourceOld) ∗ frame ==∗
      ∃ t',
        ⌜Activation.Step targetProgram t
          (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
          (.inl (seq (.val [.poison]) targetTail)) t' ∧
          Activation.Step sourceProgram s
          (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)
          (.inl (seq (.val [.poison]) sourceTail)) s' ∧
          BlocksEqual s'.calls s'.blocks t'.blocks ∧
          PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s'⌝ ∗
        World callName table t' s' ∗ Fragment callName c payload ∗
        Views tagName targetName sourceName (activateKind tags tag)
          (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue)) t' s' ∗
        TagView.Fragment tagName tag .active ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer targetValue)) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame := by
  iintro ⟨calls, owned, views, reserved, targetFull, sourceFull, frame⟩
  ihave ⟨%located, calls, owned⟩ := ensuring_access ensures $$ [$calls $owned]
  iunfold Views at views
  icases views with ⟨%interp, tags, target, source⟩
  ihave ⟨%kind, tags, reserved⟩ := TagView.lookup $$ [$tags $reserved]
  icombine target targetFull gives %lookupT
  icombine source sourceFull gives %lookupS
  have targetControl : ReservedControl t loc tag targetOld :=
    interp.target.control kind (selected_byte lookupT)
  have sourceControl : ReservedControl s loc tag sourceOld :=
    interp.source.control kind (selected_byte lookupS)
  obtain ⟨t', targetStep, after⟩ := match_activation
    (targetProgram := targetProgram) (targetValue := targetValue) (targetTail := targetTail)
    related guards located.2.1 sourceControl targetControl sourceStep
  ihave views : Views tagName targetName sourceName tags mt ms t s $$ [tags target source]
  · iunfold Views
    iframe tags target source %interp
  ihave ⟨calls, owned, frame⟩ := frame_writes targetStep sourceStep
    iprop(Fragment callName c payload ∗ frame) $$ [$calls $owned $frame]
  imod TagView.Mixed.activate separateT separateS targetStep sourceStep
    iprop(World callName table t' s' ∗ Fragment callName c payload ∗ frame)
    $$ [$views $reserved $targetFull $sourceFull $calls $owned $frame]
    with ⟨%aliases, views, active, targetFull, sourceFull, calls, owned, frame⟩
  imodintro
  iexists t'
  iframe calls owned views active targetFull sourceFull frame
  ipureintro
  exact ⟨targetStep, sourceStep, after, aliases⟩

theorem activate_from_source_safe {initial current : Example18.Pool} {schedule : List Nat} {i : Nat}
    (safe : Concurrent.PoolSafe (Activation.Step sourceProgram) initial)
    (reached : Concurrent.PoolSteps (Activation.Step sourceProgram) initial schedule current)
    (found : current.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (related : BlocksEqual current.state.calls current.state.blocks t.blocks)
    (guards : SelectedGuardsAgree t current.state loc.1)
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World callName table t current.state ∗ Fragment callName c payload ∗
        Views tagName targetName sourceName tags mt ms t current.state ∗ TagView.Fragment tagName tag .reserved ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 targetOld) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 sourceOld) ∗ frame ==∗
      ∃ t' s',
        ⌜Activation.Step targetProgram t
          (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
          (.inl (seq (.val [.poison]) targetTail)) t' ∧
          Activation.Step sourceProgram current.state
          (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)
          (.inl (seq (.val [.poison]) sourceTail)) s' ∧
          BlocksEqual s'.calls s'.blocks t'.blocks ∧
          PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s'⌝ ∗
        World callName table t' s' ∗ Fragment callName c payload ∗
        Views tagName targetName sourceName (activateKind tags tag)
          (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue)) t' s' ∗
        TagView.Fragment tagName tag .active ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer targetValue)) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame := by
  obtain ⟨out, next, step⟩ := safe reached found
  obtain ⟨rfl, _⟩ := Activation.literal_store_step_iff.mp step
  iintro resources
  imod activate_available (targetProgram := targetProgram) (targetValue := targetValue)
    (targetTail := targetTail) ensures related guards step separateT separateS frame
    $$ resources with ⟨%targetNext, restored⟩
  imodintro
  iexists targetNext, next
  iexact restored


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
