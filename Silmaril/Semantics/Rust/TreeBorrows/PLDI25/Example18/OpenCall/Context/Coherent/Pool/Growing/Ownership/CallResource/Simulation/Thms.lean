module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Initial
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Step

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open OpenCall (Program ScalarRel seq)
open CallResource (Ensures Payload)
open TagView.Mixed (activateKind writeByte PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

/-- Project an authoritative call entry and its exact nested lookup into the path-indexed call payload. -/
theorem projected_ensures {layout : Sparse.Layout} {table : CallResource.Table}
    {call : CallId} {payload : Payload} {loc : Location} {tag : Sparse.NumericTag}
    (found : get? table call = some payload) (ensures : Ensures payload tag loc) :
    ∃ entries, callProjection layout table call = some entries ∧
      (layout.path loc.1 tag, loc) ∈ entries :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.projected_ensures found ensures

/-- The actual literal write preserves every item layout and therefore every projected tag path. -/
theorem literal_write_layout {program : Program} {s s' : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Example18.Thread}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) tail) out s') :
    s'.blocks.layout = s.blocks.layout :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.literal_write_layout actual

/-- Restore StateRel against the new tables and the actual source layout. -/
theorem restore_projection {scalar : OpenCall.ScalarRel} {table : CallResource.Table}
    {tags : TagView.Table} {mt : HeapView.Map} {s t s' t' : Sparse.State}
    {call : CallId} {payload : Payload} {loc : Location} {tag : Sparse.NumericTag}
    {sourceProgram targetProgram : Program} {sourceValue targetValue : Int}
    {sourceTail targetTail : Source.Expr} {sourceOut targetOut : Example18.Thread}
    (held : StateRel scalar (heapletProjection s.blocks.layout tags mt) (callProjection s.blocks.layout table) t s)
    (found : get? table call = some payload) (ensures : Ensures payload tag loc)
    (reserved : get? tags tag = some .reserved)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    StateRel scalar (heapletProjection s'.blocks.layout (activateKind tags tag)
      (writeByte mt tag loc (.integer targetValue))) (callProjection s'.blocks.layout table) t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.restore_projection held found ensures reserved sourceStep targetStep

section IrisRules

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
variable {names : Names} {scalar : ScalarRel} {table : CallResource.Table}
variable {call : CallId} {payload : Payload} {tags : TagView.Table} {mt ms : HeapView.Map}
variable {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
variable {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
variable {targetTail sourceTail : Source.Expr}

local bi (IProp GF)

/-- Derive a target write from the actual source write, closing one Iris world over the updated tables. -/
theorem match_write {t s s' : Sparse.State}
    (ensures : Ensures payload tag loc)
    (actual : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)
      (.inl (seq (.val [.poison]) sourceTail)) s')
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World names scalar table tags mt ms t s ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .reserved loc tag targetOld sourceOld ∗ frame ==∗
      ∃ t',
        ⌜Activation.Step targetProgram t
          (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
          (.inl (seq (.val [.poison]) targetTail)) t' ∧
          PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s'⌝ ∗
        World names scalar table (activateKind tags tag)
          (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue)) t' s' ∗
        CallResource.Fragment names.calls call payload ∗
        Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.match_write ensures actual separateT separateS frame

/-- Establish target reducibility and match every actual target selection at the original
slot, returning the restored world and both indexed poison continuations. -/
theorem selected_write {t s initial : Example18.Pool} {schedule : List Nat} {i : Nat}
    (safe : Concurrent.PoolSafe (Activation.Step sourceProgram) initial)
    (reached : Concurrent.PoolSteps (Activation.Step sourceProgram) initial schedule s)
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World names scalar table tags mt ms t.state s.state ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .reserved loc tag targetOld sourceOld ∗ frame ==∗
      ⌜∃ next, Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ ∗
      (∀ next : Example18.Pool, ⌜Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ -∗ |==>
        ∃ back : Example18.Pool,
          ⌜Concurrent.PoolStep (Activation.Step sourceProgram) s i back ∧
            Resumed i (seq (.val [.poison]) targetTail) t next ∧
            Resumed i (seq (.val [.poison]) sourceTail) s back ∧
            PublicAliasesDisabled tags mt loc next.state ∧ PublicAliasesDisabled tags ms loc back.state⌝ ∗
          World names scalar table (activateKind tags tag)
            (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue))
            next.state back.state ∗ CallResource.Fragment names.calls call payload ∗
          Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.selected_write safe reached targetAt sourceAt ensures separateT separateS frame


/-- Selected protected write under an actual caller let. Its full state and
ownership update is shared with the bare rule. -/
theorem selected_write_in_let {t s initial : Example18.Pool} {schedule : List Nat} {i : Nat}
    {binder : Option String} {outerT outerS : Source.Expr}
    (safe : Concurrent.PoolSafe (Activation.Step sourceProgram) initial)
    (reached : Concurrent.PoolSteps (Activation.Step sourceProgram) initial schedule s)
    (targetAt : t.threads[i]? =
      some (.inl (.letE binder (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) outerT)))
    (sourceAt : s.threads[i]? =
      some (.inl (.letE binder (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) outerS)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World names scalar table tags mt ms t.state s.state ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .reserved loc tag targetOld sourceOld ∗ frame ==∗
      ⌜∃ next, Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ ∗
      (∀ next : Example18.Pool, ⌜Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ -∗ |==>
        ∃ back : Example18.Pool,
          ⌜Concurrent.PoolStep (Activation.Step sourceProgram) s i back ∧
            Resumed i (.letE binder (seq (.val [.poison]) targetTail) outerT) t next ∧
            Resumed i (.letE binder (seq (.val [.poison]) sourceTail) outerS) s back ∧
            PublicAliasesDisabled tags mt loc next.state ∧ PublicAliasesDisabled tags ms loc back.state⌝ ∗
          World names scalar table (activateKind tags tag)
            (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue))
            next.state back.state ∗ CallResource.Fragment names.calls call payload ∗
          Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.selected_write_in_let safe reached targetAt sourceAt ensures separateT separateS frame

/-- Allocate the four authorities and interpret the actual empty physical states. -/
theorem init_empty (scalar : OpenCall.ScalarRel) :
    ⊢ |==> ∃ names : Names,
      World (GF := GF) names scalar ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.init_empty scalar

end IrisRules

/-- Consume the exact post-write slot lookup in the physical anonymous let rule. -/
theorem discard_poison {program : Program} {before after : Example18.Pool} {i : Nat}
    {tail : Source.Expr} (held : Resumed i (seq (.val [.poison]) tail) before after) :
    let next := after.replace i (asThread tail) after.state
    Concurrent.PoolStep (Activation.Step program) after i next ∧
      next.threads[i]? = some (asThread tail) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.discard_poison held

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
