module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Resource
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Activate
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Directional
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Disabled

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open OpenCall (Program seq)
open ProtectorEnd (BlocksEqual)
open ProtectedWrite (DisabledInPractice writeItem)
open TagView (Live)
open TagView.Mixed (ReservedControl PrivateSeparated Views PublicAliasesDisabled byteAt writeByte activateKind)
open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

section Physical

/-- Interpret the exact nested ensuring-access lookup in the authoritative call map. -/
theorem protected_of_lookup {table : Table} {s : Sparse.State} {c : CallId} {payload : Payload}
    {tag : Sparse.NumericTag} {loc : Location}
    (interp : Interprets table s) (atCall : get? table c = some payload)
    (ensures : Ensures payload tag loc) : ProtectedAt s c tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.protected_of_lookup interp atCall ensures

/-- Recover the exact physical writer, its strong protector and its live guard. -/
theorem live_guard {s : Sparse.State} {c : CallId} {tag : Sparse.NumericTag} {loc : Location}
    (protectedAt : ProtectedAt s c tag loc) :
    ∃ tree writer, s.blocks loc.1 = some tree ∧
      tree.find? (fun item => item.info.tag == tag) = some writer ∧
      writer.info.protector = some ⟨c, .strong⟩ ∧
      protectorActive s.calls writer.info.protector = true ∧ Live writer loc.2 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.live_guard protectedAt

variable {program : Program} {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
variable {stored : Int} {tail : Source.Expr} {out : Thread}

/-- Construct the actual literal store from the placed writer, its Reserved control, and the foreign guard condition. -/
theorem reserved_step {c : CallId} {old : Sparse.Scalar}
    (protectedAt : ProtectedAt s c tag loc) (control : ReservedControl s loc tag old)
    (clear : ForeignClear s loc tag) :
    ∃ next, Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail)
      (.inl (seq (.val [.poison]) tail)) next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.reserved_step protectedAt control clear

/-- Invert a physical store to exclude an initialized live foreign blocker. -/
theorem clear_of_step
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    ForeignClear s loc tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.clear_of_step actual

/-- The guard condition transports along equality of the selected block and the live call set. -/
theorem clear_transport {t : Sparse.State} (sameBlock : t.blocks loc.1 = s.blocks loc.1)
    (sameCalls : t.calls = s.calls) (clear : ForeignClear s loc tag) : ForeignClear t loc tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.clear_transport sameBlock sameCalls clear

/-- For the certified writer, the foreign guard condition characterizes runtime reducibility exactly. -/
theorem reserved_reducible_iff {c : CallId} {old : Sparse.Scalar}
    (protectedAt : ProtectedAt s c tag loc) (control : ReservedControl s loc tag old) :
    Concurrent.Reducible (Activation.Step program) s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) ↔ ForeignClear s loc tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.reserved_reducible_iff protectedAt control

/-- Reachable source safety rules out a blocker at the actually selected literal store. -/
theorem source_clear_of_safe {initial current : Example18.Pool} {schedule : List Nat} {i : Nat}
    (safe : Concurrent.PoolSafe (Activation.Step program) initial)
    (reached : Concurrent.PoolSteps (Activation.Step program) initial schedule current)
    (found : current.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail))) :
    ForeignClear current.state loc tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.source_clear_of_safe safe reached found

/-- Physical writes retain the interpreted strong protector and its enabled initialized permission. -/
theorem protected_after_write {c : CallId} {other : Sparse.NumericTag} {watched : Location}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (protectedAt : ProtectedAt s c other watched) : ProtectedAt s' c other watched :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.protected_after_write actual protectedAt

/-- Restore every interpreted call-map entry after a physical store. -/
theorem interp_after_write {table : Table}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (held : Interprets table s) : Interprets table s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.interp_after_write actual held

/-- Transport the absence of the physical foreign blocker along forward block agreement. -/
theorem clear_directional {s t : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    {sourceOld targetOld : Sparse.Scalar}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceControl : ReservedControl s loc tag sourceOld)
    (targetControl : ReservedControl t loc tag targetOld)
    (clear : ForeignClear s loc tag) : ForeignClear t loc tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.clear_directional related guards sourceControl targetControl clear

/-- The range write preserves a disabled ancestor at every covered offset. -/
theorem disabled_after_mapped_write_range {calls actualCalls : List CallId} {old next : Sparse.Tree}
    {via tag witness : Tag} {off : Int} {offsets : List Int}
    (guards : ∀ item ∈ old, protectorActive actualCalls item.info.protector =
      protectorActive calls item.info.protector)
    (run : old.mapM (writeItem actualCalls via offsets) = some next)
    (covered : off ∈ offsets)
    (oldDisabled : DisabledInPractice calls (old.map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls (next.map (Sparse.Item.project off)) tag witness :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.disabled_after_mapped_write_range guards run covered oldDisabled

/-- Preserve the same disabled-ancestor witness at the written byte
through the actual sparse write, under agreement on the old guards. -/
theorem disabled_after_mapped_write {calls actualCalls : List CallId} {old next : Sparse.Tree}
    {via tag witness : Tag} {off : Int}
    (guards : ∀ item ∈ old, protectorActive actualCalls item.info.protector =
      protectorActive calls item.info.protector)
    (run : old.mapM (writeItem actualCalls via [off]) = some next)
    (oldDisabled : DisabledInPractice calls (old.map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls (next.map (Sparse.Item.project off)) tag witness :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.disabled_after_mapped_write guards run oldDisabled

/-- Restore the forward block relation after the two actual writes. -/
theorem blocks_after_activation {sourceProgram targetProgram : Program} {s t s' t' : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {sourceValue targetValue : Int}
    {sourceTail targetTail : Source.Expr} {sourceOut targetOut : Thread}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    BlocksEqual s'.calls s'.blocks t'.blocks :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.blocks_after_activation related guards sourceStep targetStep

/-- Derive the actual target write and restore forward block agreement from a source write. -/
theorem match_activation {sourceProgram targetProgram : Program} {s t s' : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {sourceValue targetValue : Int}
    {sourceTail targetTail : Source.Expr} {sourceOut : Thread}
    {c : CallId} {sourceOld targetOld : Sparse.Scalar}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (targetProtected : ProtectedAt t c tag loc)
    (sourceControl : ReservedControl s loc tag sourceOld) (targetControl : ReservedControl t loc tag targetOld)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s') :
    ∃ next, Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
      (.inl (seq (.val [.poison]) targetTail)) next ∧
      BlocksEqual s'.calls s'.blocks next.blocks :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.match_activation related guards targetProtected sourceControl targetControl sourceStep

/-- With the existing equal-call-set `StateRel`, restore its heap and
private-ownership clauses as well as forward block agreement. -/
theorem state_after_activation {sourceProgram targetProgram : Program} {s t s' t' : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {sourceValue targetValue : Int}
    {sourceTail targetTail : Source.Expr} {sourceOut targetOut : Thread}
    {scalar : Sparse.Scalar → Sparse.Scalar → Prop} {view : HeapletView} {owners : CallMap}
    {c : CallId} {payload : List (Tag × Location)}
    (related : StateRel scalar view owners t s)
    (entry : owners c = some payload) (owned : (s.blocks.layout.path loc.1 tag, loc) ∈ payload)

    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    StateRel scalar (activatedView view (s.blocks.layout.path loc.1 tag) loc) owners t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.state_after_activation related entry owned sourceStep targetStep

end Physical

section Resource

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {table : Table} {c : CallId} {payload : Payload}

local bi (IProp GF)

/-- An owned full call payload agrees exactly with its authoritative entry. -/
theorem lookup :
    ⊢ Authority (GF := GF) name table ∗ Fragment name c payload -∗
      ⌜get? table c = some payload⌝ ∗ Authority name table ∗ Fragment name c payload :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.lookup

/-- Two full fragments for the same call ID cannot coexist. -/
theorem exclusive {other : Payload} :
    ⊢ Fragment (GF := GF) name c payload -∗ Fragment name c other -∗ ⌜False⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.exclusive

/-- Read the owned call payload into the protected placement in both physical states. -/
theorem ensuring_access {t s : Sparse.State} {tag : Sparse.NumericTag} {loc : Location}
    (ensures : Ensures payload tag loc) :
    ⊢ World (GF := GF) name table t s ∗ Fragment name c payload -∗
      ⌜get? table c = some payload ∧ ProtectedAt t c tag loc ∧ ProtectedAt s c tag loc⌝ ∗
        World name table t s ∗ Fragment name c payload :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.ensuring_access ensures

/-- Restore the same call-map authority after both physical writes under any frame. -/
theorem frame_writes {t s t' s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    {targetValue sourceValue : Int} {targetProgram sourceProgram : Program}
    {targetTail sourceTail : Source.Expr} {targetOut sourceOut : Thread}
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t')
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (frame : IProp GF) :
    ⊢ World name table t s ∗ frame -∗ World name table t' s' ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.frame_writes targetStep sourceStep frame

end Resource

section Activate

variable {GF : BundledGFunctors} [Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
variable {callName tagName targetName sourceName : GName}
variable {table : Table} {c : CallId} {payload : Payload}
variable {tags : TagView.Table} {mt ms : HeapView.Map} {t s : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag}
variable {targetOld sourceOld : Sparse.Scalar} {targetValue sourceValue : Int}
variable {targetProgram sourceProgram : Program} {targetTail sourceTail : Source.Expr}

local bi (IProp GF)

/-- Match the actual source write and carry the call resource through mixed activation. -/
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
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.activate_available ensures related guards sourceStep separateT separateS frame

/-- Derive both activation steps from reachable source safety with agreement of the selected block and call set. -/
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
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.activate_from_source_safe safe reached found ensures related guards separateT separateS frame

end Activate

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
