module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Projection
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Ensures Payload)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open TagView.Mixed (Views activateKind writeByte PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
variable {names : Names} {scalar : ScalarRel} {table : CallResource.Table}
variable {call : CallId} {payload : Payload} {tags : TagView.Table} {mt ms : HeapView.Map}
variable {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
variable {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
variable {targetTail sourceTail : Source.Expr}

local bi (IProp GF)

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
        Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame := by
  iintro ⟨world, owned, writer, frame⟩
  iunfold World at world
  icases world with ⟨%related, calls, views⟩
  iunfold Writer at writer
  icases writer with ⟨kind, bytesT, bytesS⟩
  ihave ⟨%atCall, calls, owned⟩ := CallResource.ensuring_access ensures $$ [$calls $owned]
  iunfold Views at views
  icases views with ⟨%interp, kinds, target, source⟩
  ihave ⟨%atKind, kinds, kind⟩ := TagView.lookup $$ [$kinds $kind]
  ihave views : Views names.tags names.target names.source tags mt ms t s $$ [kinds target source]
  · iunfold Views
    iframe kinds target source %interp
  have guards : CallResource.SelectedGuardsAgree t s loc.1 := fun _ _ => by rw [related.calls]
  imod CallResource.activate_available (targetProgram := targetProgram) (targetValue := targetValue)
    (targetTail := targetTail) ensures related.blocks guards actual separateT separateS frame
    $$ [$calls $owned $views $kind $bytesT $bytesS $frame]
    with ⟨%t', %steps, calls, owned, views, kind, bytesT, bytesS, frame⟩
  have restored := restore_projection related atCall.1 ensures atKind actual steps.1
  imodintro
  iexists t'
  iunfold World
  iunfold Writer
  iframe calls owned views kind bytesT bytesS frame %restored
  ipureintro
  exact ⟨steps.1, steps.2.2.2⟩

private theorem literal_unique {p : Program} {s s' s'' : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr}
    {out out' : Example18.Thread}
    (left : Activation.Step p s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) tail) out s')
    (right : Activation.Step p s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) tail) out' s'') :
    out = out' ∧ s' = s'' := by
  obtain ⟨rfl, _, _, _, lFound, lWrite, rfl⟩ := Activation.literal_store_step_iff.mp left
  obtain ⟨rfl, _, _, _, rFound, rWrite, rfl⟩ := Activation.literal_store_step_iff.mp right
  cases Option.some.inj (lFound.symm.trans rFound)
  cases Option.some.inj (lWrite.symm.trans rWrite)
  exact ⟨rfl, rfl⟩

private theorem resumed_replace {pool : Example18.Pool} {i : Nat} {s' : Sparse.State}
    {current next : Source.Expr} (selected : pool.threads[i]? = some (.inl current)) :
    Resumed i next pool (pool.replace i (.inl next) s') := by
  have valid := (List.getElem?_eq_some_iff.mp selected).1
  exact ⟨List.getElem?_set_self valid, fun apart => List.getElem?_set_ne apart, List.length_set⟩

private theorem selected_write_framed {t s initial : Example18.Pool} {schedule : List Nat} {i : Nat}
    {fillT fillS : Source.Expr → Source.Expr}
    (shapeT : ∀ {before after th}, Activation.Step targetProgram before
      (fillT (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)) th after ↔
      th = .inl (fillT (seq (.val [.poison]) targetTail)) ∧ Activation.Step targetProgram before
        (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
        (.inl (seq (.val [.poison]) targetTail)) after)
    (shapeS : ∀ {before after th}, Activation.Step sourceProgram before
      (fillS (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)) th after ↔
      th = .inl (fillS (seq (.val [.poison]) sourceTail)) ∧ Activation.Step sourceProgram before
        (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)
        (.inl (seq (.val [.poison]) sourceTail)) after)
    (safe : Concurrent.PoolSafe (Activation.Step sourceProgram) initial)
    (reached : Concurrent.PoolSteps (Activation.Step sourceProgram) initial schedule s)
    (targetAt : t.threads[i]? =
      some (.inl (fillT (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail))))
    (sourceAt : s.threads[i]? =
      some (.inl (fillS (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail))))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World names scalar table tags mt ms t.state s.state ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .reserved loc tag targetOld sourceOld ∗ frame ==∗
      ⌜∃ next, Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ ∗
      (∀ next : Example18.Pool, ⌜Concurrent.PoolStep (Activation.Step targetProgram) t i next⌝ -∗ |==>
        ∃ back : Example18.Pool,
          ⌜Concurrent.PoolStep (Activation.Step sourceProgram) s i back ∧
            Resumed i (fillT (seq (.val [.poison]) targetTail)) t next ∧
            Resumed i (fillS (seq (.val [.poison]) sourceTail)) s back ∧
            PublicAliasesDisabled tags mt loc next.state ∧ PublicAliasesDisabled tags ms loc back.state⌝ ∗
          World names scalar table (activateKind tags tag)
            (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue))
            next.state back.state ∗ CallResource.Fragment names.calls call payload ∗
          Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame) := by
  obtain ⟨out, s', sourceEdge⟩ := safe reached sourceAt
  have sourceStep := (shapeS.mp sourceEdge).2
  iintro initialWorld
  imod match_write (targetProgram := targetProgram) (targetValue := targetValue) (targetTail := targetTail)
    ensures sourceStep separateT separateS frame $$ initialWorld with ⟨%t', %steps, world, call, writer, frame⟩
  let nextCode := fillT (seq (.val [.poison]) targetTail)
  let backCode := fillS (seq (.val [.poison]) sourceTail)
  let nextT := t.replace i (.inl nextCode) t'
  let nextS := s.replace i (.inl backCode) s'
  have targetPhysical : Concurrent.PoolStep (Activation.Step targetProgram) t i nextT :=
    .run targetAt (shapeT.mpr ⟨rfl, steps.1⟩)
  have sourcePhysical : Concurrent.PoolStep (Activation.Step sourceProgram) s i nextS :=
    .run sourceAt (shapeS.mpr ⟨rfl, sourceStep⟩)
  imodintro
  isplitr [world call writer frame]
  · ipureintro
    exact ⟨nextT, targetPhysical⟩
  · iintro %next %actual
    have same : next = nextT := by
      cases actual with
      | run found edge =>
        cases Sum.inl.inj (Option.some.inj (found.symm.trans targetAt))
        obtain ⟨rfl, physical⟩ := shapeT.mp edge
        obtain ⟨_, rfl⟩ := literal_unique physical steps.1
        rfl
    subst next
    imodintro
    iexists nextS
    dsimp only [nextT, nextS, Concurrent.Pool.replace]
    iframe world call writer frame
    ipureintro
    exact ⟨sourcePhysical, resumed_replace targetAt, resumed_replace sourceAt, steps.2⟩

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
          Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame) := by
  apply selected_write_framed (fillT := id) (fillS := id) _ _ safe reached targetAt sourceAt
    ensures separateT separateS frame
  all_goals
    intro before after th
    exact ⟨fun edge => ⟨(Activation.literal_store_step_iff.mp edge).1,
      (Activation.literal_store_step_iff.mp edge).1 ▸ edge⟩, fun ⟨rfl, edge⟩ => edge⟩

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
          Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame) := by
  apply selected_write_framed (fillT := fun rhs => .letE binder rhs outerT)
    (fillS := fun rhs => .letE binder rhs outerS) _ _ safe reached targetAt sourceAt
    ensures separateT separateS frame
  all_goals
    intro before after th
    exact Callee.running_let_step_iff rfl (fun edge => (Activation.literal_store_step_iff.mp edge).1)

theorem discard_poison {program : Program} {before after : Example18.Pool} {i : Nat}
    {tail : Source.Expr} (held : Resumed i (seq (.val [.poison]) tail) before after) :
    let next := after.replace i (asThread tail) after.state
    Concurrent.PoolStep (Activation.Step program) after i next ∧
      next.threads[i]? = some (asThread tail) := by
  refine ⟨.run held.selected (.inl ⟨tail, ?_, rfl⟩), ?_⟩
  · exact ⟨[], _, _, rfl, rfl, .pure (.letPS (r := .val [.poison]) rfl)⟩
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp held.selected).1

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
