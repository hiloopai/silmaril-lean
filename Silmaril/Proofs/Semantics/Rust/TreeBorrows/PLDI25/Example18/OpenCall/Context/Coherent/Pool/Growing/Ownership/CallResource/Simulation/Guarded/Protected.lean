module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Replay
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Ensures Payload)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open TagView.Mixed (PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

theorem protected_replay {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s ready : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : ready.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (replay : Replay (Activation.Step sourceProgram) i s ready)
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ((world ⟨reservedPhase, i, t, s⟩ ∗ localResources ⟨reservedPhase, i, t, s⟩) ⊢ |==>
      (world ⟨reservedPhase, i, t, ready⟩ ∗ localResources ⟨reservedPhase, i, t, ready⟩)) →
    (⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Concurrent.PoolStep (Activation.Step sourceProgram) ready i back ∧
          Resumed i (seq (.val [.poison]) targetTail) t next ∧
          Resumed i (seq (.val [.poison]) sourceTail) ready back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s))) := by
  intro reservedPhase activePhase world localResources sim restore
  dsimp only [world, localResources] at restore
  dsimp only [sim, world, localResources]
  iintro continuation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%current, world, owned⟩
  imod restore $$ [$world $owned] with ⟨world, owned⟩
  have path := replay
  obtain ⟨_, reached⟩ := path
  iunfold writeWorld at world
  iunfold writerResources at owned
  icases owned with ⟨call, writer⟩
  imod selected_write (targetProgram := targetProgram) current.1 reached targetAt sourceAt
    ensures separateT separateS _ $$ [$world $call $writer $continuation] with ⟨progress, handle⟩
  imodintro
  iunfold Advance
  iunfold Select
  isplitl [progress]
  · iexact progress
  · iintro %next %targetPhysical
    imod handle $$ %next %targetPhysical with ⟨%back, %matched, world, call, writer, continuation⟩
    have nextSafe : Concurrent.PoolSafe (Activation.Step sourceProgram) back :=
      replay_safe (replay_single matched.1) (replay_safe replay current.1)
    have targetLookup : (next.threads[i]?).isSome = true := by simp [matched.2.1.selected]
    have sourceLookup : (back.threads[i]?).isSome = true := by simp [matched.2.2.1.selected]
    ihave laterSim := continuation $$ %next %back %matched
    imodintro
    iunfold Matched
    iexists activePhase, ready, back
    isplitr [world call writer laterSim]
    · ipureintro
      exact ⟨replay, matched.1⟩
    · inext
      isplitr [laterSim]
      · iunfold Input
        iunfold writeWorld
        iunfold writerResources
        dsimp only [Position.after, activePhase, WritePhase.activate, reservedPhase]
        iframe world call writer
        ipureintro
        exact ⟨nextSafe, targetLookup, sourceLookup⟩
      · dsimp only [Position.after]
        iexact laterSim

theorem protected_write {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Resumed i (seq (.val [.poison]) targetTail) t next ∧
          Resumed i (seq (.val [.poison]) sourceTail) s back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) := by
  intro reservedPhase activePhase world localResources sim
  dsimp only [sim, world, localResources]
  iintro continuation
  iapply (protected_replay (targetProgram := targetProgram)
    targetAt sourceAt replay_refl ensures separateT separateS post bupd_intro) $$ [continuation]
  iintro %next %back %matched
  iapply continuation $$ %next %back %matched.2

theorem protected_source_let {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.val [.poison])
        (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail))))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Concurrent.PoolSteps (Activation.Step sourceProgram) s [i, i] back ∧
          Resumed i (seq (.val [.poison]) targetTail) t next ∧
          Resumed i (seq (.val [.poison]) sourceTail) s back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) := by
  intro reservedPhase activePhase world localResources sim
  let redex := seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail
  let ready := s.replace i (asThread redex) s.state
  dsimp only [sim, world, localResources]
  have bind : Concurrent.PoolStep (Activation.Step sourceProgram) s i ready :=
    .run sourceAt (PhaseScheduler.poison_let_iff.mpr ⟨rfl, rfl⟩)
  have sourceReady : ready.threads[i]? = some (.inl redex) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp sourceAt).1
  have restore : (world ⟨reservedPhase, i, t, s⟩ ∗ localResources ⟨reservedPhase, i, t, s⟩) ⊢ |==>
      (world ⟨reservedPhase, i, t, ready⟩ ∗ localResources ⟨reservedPhase, i, t, ready⟩) := by
    dsimp only [world, localResources, ready, writeWorld, writerResources, Concurrent.Pool.replace]
    exact bupd_intro
  iintro continuation
  iapply (protected_replay (targetProgram := targetProgram)
    targetAt sourceReady (replay_single bind) ensures separateT separateS post restore) $$ [continuation]
  iintro %next %back %matched
  have combined : Concurrent.PoolSteps (Activation.Step sourceProgram) s [i, i] back :=
    .cons bind (.cons matched.1 .refl)
  have sourceResume : Resumed i (seq (.val [.poison]) sourceTail) s back := by
    obtain ⟨selected, foreign, length⟩ := matched.2.2.1
    exact ⟨selected, fun apart => (foreign apart).trans (List.getElem?_set_ne apart),
      length.trans List.length_set⟩
  have endpoint : Concurrent.PoolSteps (Activation.Step sourceProgram) s [i, i] back ∧
      Resumed i (seq (.val [.poison]) targetTail) t next ∧
      Resumed i (seq (.val [.poison]) sourceTail) s back ∧
      PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state :=
    ⟨combined, matched.2.1, sourceResume, matched.2.2.2⟩
  iapply continuation $$ %next %back %endpoint

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
