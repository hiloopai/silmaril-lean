module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Protected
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

variable {GF : BundledGFunctors}

local bi (IProp GF)

private theorem poison_successor {program : Program} {t next : Example18.Pool} {i : Nat} {rest : Source.Expr}
    (found : t.threads[i]? = some (.inl (seq (.val [.poison]) rest)))
    (actual : Concurrent.PoolStep (Activation.Step program) t i next) :
    next = t.replace i (asThread rest) t.state := by
  cases actual with
  | run selected edge =>
    cases Sum.inl.inj (Option.some.inj (selected.symm.trans found))
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.poison_let_iff.mp edge
    rfl

theorem least_poison {Phase : Type} {p : Position Phase} {program : Program} {sourceStep : Step}
    {world localResources post rec : Assertion GF Phase} {rest : Source.Expr}
    (found : p.target.threads[p.slot]? = some (.inl (seq (.val [.poison]) rest))) :
    let next := p.target.replace p.slot (asThread rest) p.target.state
    let after := p.after p.phase next p.source
    (Input sourceStep world localResources p ⊢ Input sourceStep world localResources after) →
    (body (Activation.Step program) sourceStep world localResources post rec after ⊢
      body (Activation.Step program) sourceStep world localResources post rec p) := by
  intro next after frame
  iintro least
  iapply least_target
  iintro input
  iunfold Select
  imodintro
  isplitr [input least]
  · ipureintro
    exact ⟨next, .run found (PhaseScheduler.poison_let_iff.mpr ⟨rfl, rfl⟩)⟩
  · iintro %actualNext %actual
    have forced := poison_successor found actual
    change actualNext = next at forced
    subst actualNext
    ihave restored := frame $$ input
    imodintro
    iunfold TargetOnly
    iexists p.phase
    iframe restored least

variable [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

theorem protected_after_let {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.val [.poison])
        (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail))))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let redex := seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail;
    let mid := t.replace i (asThread redex) t.state;
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Resumed i (seq (.val [.poison]) targetTail) mid next ∧
          Resumed i (seq (.val [.poison]) sourceTail) s back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) := by
  intro redex mid reservedPhase activePhase world localResources sim
  dsimp only [sim, world, localResources]
  let before : Position WritePhase := ⟨reservedPhase, i, t, s⟩
  let after : Position WritePhase := ⟨reservedPhase, i, mid, s⟩
  have atMid : mid.threads[i]? = some (.inl redex) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp targetAt).1
  have frame : Input (Activation.Step sourceProgram) world localResources before ⊢
      Input (Activation.Step sourceProgram) world localResources after := by
    dsimp only [world, localResources]
    iunfold Input
    iintro ⟨%held, world, localResources⟩
    have restored : Concurrent.PoolSafe (Activation.Step sourceProgram) s ∧
        (mid.threads[i]?).isSome = true ∧ (s.threads[i]?).isSome = true :=
      ⟨held.1, by simp [atMid], held.2.2⟩
    iunfold writeWorld at world
    iunfold writerResources at localResources
    iunfold writeWorld
    iunfold writerResources
    dsimp only [before, after, mid, Concurrent.Pool.replace]
    iframe world localResources
    ipureintro
    exact restored
  iintro continuation
  iapply unfold_sim.mpr
  iapply (least_poison (p := before) targetAt frame)
  iapply unfold_sim.mp
  dsimp only [world, localResources, before, Position.after]
  iapply (protected_write (targetProgram := targetProgram) atMid sourceAt ensures separateT separateS post)
    $$ continuation

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
