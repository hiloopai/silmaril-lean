module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Protected
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.TargetOnly

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open OpenCall (Program ScalarRel seq)
open CallResource (Ensures Payload)
open TagView.Mixed (PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI

/-- The empty replay keeps the physical source pool. -/
theorem replay_refl {sourceStep : Step} {i : Nat} {p : Example18.Pool} :
    Replay sourceStep i p p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_refl

/-- A physical selection supplies a one-step source replay. -/
theorem replay_single {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (step : Concurrent.PoolStep sourceStep p i q) :
    Replay sourceStep i p q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_single step

/-- Prefix any reachable source run by the actual replay to transport safety. -/
theorem replay_safe {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) (safe : Concurrent.PoolSafe sourceStep p) :
    Concurrent.PoolSafe sourceStep q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_safe replay safe

/-- Append a positive selection and record the combined same-slot schedule. -/
theorem replay_then_step {sourceStep : Step} {i : Nat} {p q r : Example18.Pool}
    (replay : Replay sourceStep i p q) (step : Concurrent.PoolStep sourceStep q i r) :
    ∃ n : Nat, Concurrent.PoolSteps sourceStep p (List.replicate (n + 1) i) r :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_then_step replay step

/-- Compose two physical replays at the same slot. -/
theorem replay_trans {sourceStep : Step} {i : Nat} {p q r : Example18.Pool}
    (first : Replay sourceStep i p q) (second : Replay sourceStep i q r) :
    Replay sourceStep i p r :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_trans first second

/-- A nonempty replay has a physical last selection at the same slot. -/
theorem replay_last {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) :
    p = q ∨ ∃ before, Replay sourceStep i p before ∧ Concurrent.PoolStep sourceStep before i q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_last replay

/-- A same-slot replay preserves the pool length and every foreign slot lookup. -/
theorem replay_frame {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) :
    q.threads.length = p.threads.length ∧
      ∀ {j : Nat}, i ≠ j → q.threads[j]? = p.threads[j]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_frame replay

/-- The selected slot remains present at the actual replay endpoint. -/
theorem replay_present {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) (present : (p.threads[i]?).isSome = true) :
    (q.threads[i]?).isSome = true :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_present replay present

section Rules

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {p : Position Phase}

local bi (IProp GF)

/-- Unfold the Iris OFE fixpoint by one layer at the given slot and postcondition. -/
theorem unfold_sim :
    Sim targetStep sourceStep world localResources post p ⊣⊢
      body targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.unfold_sim

/-- Unfold the inner BI least fixpoint with the outer continuation held fixed. -/
theorem unfold_least {rec : Assertion GF Phase} :
    body targetStep sourceStep world localResources post rec p ⊣⊢
      (Input sourceStep world localResources p -∗ |==>
        Outcome targetStep sourceStep world localResources post rec p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.unfold_least

/-- Eliminate the inner fixpoint into any pre-fixed Iris assertion. -/
theorem least_iter {rec inv : Assertion GF Phase} :
    ⊢ □ (∀ q, layer targetStep sourceStep world localResources post rec inv q -∗ inv q) -∗
      ∀ q, body targetStep sourceStep world localResources post rec q -∗ inv q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_iter

/-- Use the handler for the supplied physical target selection. -/
theorem select_actual {handle : Example18.Pool → IProp GF} {next : Example18.Pool}
    (actual : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Select targetStep p handle ==∗ handle next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.select_actual actual

/-- Apply the least judgment to the actual input and open its two outcomes. -/
theorem open_least {rec : Assertion GF Phase} :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗
      Outcome targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.open_least

/-- Extract the terminal source replay and postcondition when the target has no selection. -/
theorem least_stuck_post {rec : Assertion GF Phase}
    (stuck : ∀ next, ¬ Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗ Finish sourceStep world post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_stuck_post stuck

/-- Establish the local postcondition with zero steps in the least layer. -/
theorem least_zero {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_zero

/-- Introduce an actual target-only step whose continuation stays in the least layer. -/
theorem least_target {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Select targetStep p (TargetOnly sourceStep world localResources
          (body targetStep sourceStep world localResources post rec) p)) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_target

/-- Open the restored input and least continuation at the unchanged source pool. -/
theorem target_resume {rec : Assertion GF Phase} {next : Example18.Pool} :
    ⊢ TargetOnly sourceStep world localResources
        (body targetStep sourceStep world localResources post rec) p next ==∗
      ∃ phase : Phase, Outcome targetStep sourceStep world localResources post rec
        (p.after phase next p.source) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.target_resume

/-- Consume an anonymous target-only poison binding using the actual selected successor. -/
theorem least_poison {Phase : Type} {p : Position Phase} {program : Program} {sourceStep : Step}
    {world localResources post rec : Assertion GF Phase} {rest : Source.Expr}
    (found : p.target.threads[p.slot]? = some (.inl (seq (.val [.poison]) rest))) :
    let next := p.target.replace p.slot (asThread rest) p.target.state
    let after := p.after p.phase next p.source
    (Input sourceStep world localResources p ⊢ Input sourceStep world localResources after) →
    (body (Activation.Step program) sourceStep world localResources post rec after ⊢
      body (Activation.Step program) sourceStep world localResources post rec p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_poison found

/-- Restore the world and linear resources with the target fixed, deriving replay-endpoint safety. -/
theorem replay_input {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input sourceStep world localResources p ==∗
      Input sourceStep world localResources (p.after phase p.target ready) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.replay_input replay restore

/-- Introduce the terminal replay arm. -/
theorem least_finish {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==> Finish sourceStep world post p) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_finish

/-- Reach the terminal postcondition through an actual source-only replay and resource update. -/
theorem least_finish_after {rec : Assertion GF Phase} {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ (Input sourceStep world localResources (p.after phase p.target ready) -∗ |==>
        (world (p.after phase p.target ready) ∗ post (p.after phase p.target ready))) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_finish_after replay restore

/-- Introduce an outer judgment through the terminal replay arm. -/
theorem intro_finish :
    ⊢ (Input sourceStep world localResources p -∗ |==> Finish sourceStep world post p) -∗
      Sim targetStep sourceStep world localResources post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.intro_finish

/-- Introduce a judgment through its physical paired-step branch. -/
theorem intro_step :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Advance targetStep sourceStep world localResources
          (Sim targetStep sourceStep world localResources post) p) -∗
      Sim targetStep sourceStep world localResources post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.intro_step

/-- Introduce a judgment by establishing its local postcondition and returning the world. -/
theorem intro_post :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      Sim targetStep sourceStep world localResources post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.intro_post

/-- Use the restored world and resources to unfold the successor judgment under the same later. -/
theorem resume :
    ▷ (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p) ⊢
      ▷ |==> Outcome targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.resume

/-- Consume the target selection and expose the exact source replay, positive step and guarded unfolding. -/
theorem advance_resume {next : Example18.Pool}
    (targetPhysical : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Advance targetStep sourceStep world localResources
        (Sim targetStep sourceStep world localResources post) p ==∗
      ∃ phase : Phase, ∃ ready : Example18.Pool, ∃ back : Example18.Pool,
        ⌜Replay sourceStep p.slot p.source ready ∧
          Concurrent.PoolStep sourceStep ready p.slot back ∧
          (∃ n : Nat, Concurrent.PoolSteps sourceStep p.source (List.replicate (n + 1) p.slot) back)⌝ ∗
        ▷ |==> Outcome targetStep sourceStep world localResources post
          (Sim targetStep sourceStep world localResources post) (p.after phase next back) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.advance_resume targetPhysical

end Rules

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Lift the physical one-byte protected write into an arbitrary guarded
continuation at the same slot and postcondition. -/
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
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_write targetAt sourceAt ensures separateT separateS post

/-- Match a protected write from a certified replay endpoint with the original target pool. -/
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
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s))) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_replay targetAt sourceAt replay ensures separateT separateS post

/-- Replay the actual source-only poison let, then match the protected write with an exact two-selection witness. -/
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
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_source_let targetAt sourceAt ensures separateT separateS post

/-- Compose a target-only anonymous binding with the protected paired write in the same judgment. -/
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
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_after_let targetAt sourceAt ensures separateT separateS post

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
