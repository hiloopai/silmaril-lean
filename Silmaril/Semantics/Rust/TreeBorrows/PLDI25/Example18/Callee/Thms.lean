module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open OpenCall (Program ResultRel ScalarRel PreservesCaller seq callExpr)

/-- The installed body relation contains the physical copy and let rules and
admits the standard head inversion. -/
theorem bounds (program : Program) : Source.HeadBounds (BodyHead program) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.bounds program

/-- The callee body heads present exactly the post-entry leaf reductions. -/
theorem prim_iff {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread} :
    Activation.Step program s e next s' ↔
      ∃ e', Source.PrimStep (BodyHead program) e s e' s' [] ∧ next = asThread e' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.prim_iff

/-- Admitted bodies reduce at each non-result using their checked world. -/
theorem body_progress {program : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS : Source.Expr} {t s : Sparse.State}
    (related : Body allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (running : eT.toResult = none) :
    ∃ e' t', Source.PrimStep (BodyHead program) eT t e' t' [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.body_progress related world running

/-- At a target result, the admitted source completes without changing state. -/
theorem body_finish {program : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {eT eS : Source.Expr} {s : Sparse.State}
    {rt : Source.Result}
    (related : Body allowed scalarRel resultRel eT eS) (returns : eT.toResult = some rt) :
    ∃ n rs, Source.Steps (BodyHead program) n eS s rs.toExpr s ∧ resultRel rt rs :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.body_finish related returns

/-- Match an actual admitted body step and retain the caller frame with a decreasing rank. -/
theorem body_match_ranked {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS e' : Source.Expr} {t s t' : Sparse.State}
    (related : Body allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (step : Source.PrimStep (BodyHead programT) eT t e' t' []) :
    ∃ n peer s', Source.Steps (BodyHead programS) n eS s peer s' ∧
      Body allowed scalarRel resultRel e' peer ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' ∧ exprRank e' < exprRank eT :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.body_match_ranked related world step

/-- The identity state change retains the caller frame. -/
theorem keep_pure (view : HeapletView) (owners : CallMap) (loc : Location)
    (t s : Sparse.State) : PreservesCaller view owners loc t s t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.keep_pure view owners loc t s

/-- Compose two caller frame preservations. -/
theorem keep_trans {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s t' s' t'' s'' : Sparse.State}
    (first : PreservesCaller view owners loc t s t' s')
    (next : PreservesCaller view owners loc t' s' t'' s'') :
    PreservesCaller view owners loc t s t'' s'' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.keep_trans first next

/-- Invert a literal call at the callee body's physical head relation. -/
theorem call_inv {program : Program} {s s' : Sparse.State} {name : String} {arg : Source.Result}
    {e' : Source.Expr} (prim : Source.PrimStep (BodyHead program) (callExpr name arg) s e' s' []) :
    ∃ fn, program name = some fn ∧ e' = fn.apply arg ∧ s' = s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.call_inv prim

/-- Actual runtime steps start at non-result expressions. -/
theorem step_running {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : Activation.Step program s e next s') : e.toResult = none :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.step_running step

/-- Invert and lift all steps under a running let RHS. -/
theorem let_rhs_step_iff {program : Program} {s s' : Sparse.State} {rhs rest : Source.Expr}
    {binder : Option String} {next : Thread} (running : rhs.toResult = none) :
    Activation.Step program s (.letE binder rhs rest) next s' ↔
      ∃ out : Source.Expr, Activation.Step program s rhs (asThread out) s' ∧
        next = asThread (.letE binder out rest) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.let_rhs_step_iff running

/-- Invert and lift selections under a running let RHS with a fixed residual shape. -/
theorem running_let_step_iff {program : Program} {s s' : Sparse.State} {rhs out rest : Source.Expr}
    {binder : Option String} {next : Thread} (running : rhs.toResult = none)
    (shape : ∀ {s s' next}, Activation.Step program s rhs next s' → next = asThread out) :
    Activation.Step program s (.letE binder rhs rest) next s' ↔
      next = asThread (.letE binder out rest) ∧ Activation.Step program s rhs (asThread out) s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.running_let_step_iff running shape

/-- A literal filled call dispatches the actual installed body, preserving state. -/
theorem call_let_step_iff {program : Program} {s s' : Sparse.State} {name : String}
    {arg : Source.Result} {binder : Option String} {rest : Source.Expr} {next : Thread} :
    Activation.Step program s (.letE binder (callExpr name arg) rest) next s' ↔
      ∃ fn, program name = some fn ∧ next = asThread (.letE binder (fn.apply arg) rest) ∧ s' = s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.call_let_step_iff

/-- Lift or invert the actual EndCall under an anonymous let in the installed
runtime. The reduct binds the physical poison result at the original tail. -/
theorem literal_end_call_iff {program : Program} {s s' : Sparse.State} {call : CallId}
    {tail : Source.Expr} {next : Thread} :
    Activation.Step program s (seq (.endCall (.val [.callId call])) tail) next s' ↔
      SuffixStep s (exit call) (.inl afterExit) s' ∧ next = .inl (seq (.val [.poison]) tail) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.literal_end_call_iff

/-- Returning a result to the frozen let frame performs its physical binding. -/
theorem result_let_step_iff {program : Program} {s s' : Sparse.State} {r : Source.Result}
    {binder : Option String} {rest : Source.Expr} {next : Thread} :
    Activation.Step program s (.letE binder r.toExpr rest) next s' ↔
      next = asThread (rest.bindResult binder r) ∧ s' = s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.result_let_step_iff

/-- Source reducibility at the filled call supplies source table lookup.
The matching installed target and admitted bodies give target progress. -/
theorem framed_callee_progress {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s : Sparse.State}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq eS restS)) :
    Concurrent.Reducible (Activation.Step programT) t (seq eT restT) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.framed_callee_progress tables pending world sourceReady

/-- Match every target step under the caller's let. The successor retains
the shared frame and write permissions. It is either another related
callee pair or the exact pair of resumed continuations with related
results. An empty source match strictly decreases the syntax rank. -/
theorem framed_callee_step {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s t' : Sparse.State} {next : Thread}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq eS restS))
    (targetStep : Activation.Step programT t (seq eT restT) next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step programS) n (.inl (seq eS restS)) s peer s' ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' ∧
      CallNext allowed scalarRel resultRel restT restS next peer ∧
      (n = 0 → rank next < rank (.inl (seq eT restT))) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.framed_callee_step
    tables pending world sourceReady targetStep

/-- For a selected slot, derive finite call and continuation runs from
the related program tables, the actual source lookup and the syntax
relation's decreasing body measure. -/
theorem complete_call {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {t s : Sparse.State} {name : String} {argT argS : Source.Result} {restT restS : Source.Expr}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) (args : resultRel argT argS)
    (installed : ∃ fnS, programS name = some fnS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s) :
    ∃ t' s' rt rs,
      OpenCall.ContinuationRun (Activation.Step programT) (Activation.Step programS)
        (.inl (seq (callExpr name argT) restT)) (.inl (seq (callExpr name argS) restS))
        (asThread restT) (asThread restS) t s t' s' ∧
      resultRel rt rs ∧ World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.complete_call tables args installed world

/-- The ranked fixed-pool simulation for admitted callees and admitted
continuations under one shared private frame. -/
@[expose] def simulation {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) :
    Concurrent.LocalSimulation (Activation.Step programT) (Activation.Step programS) resultRel where
  stateRel t s _ := World allowed scalarRel view owners call tag cell loc phase t s
  threadRel _ := ThreadRel allowed scalarRel resultRel
  rank _ target _ := rank target
  progress := by
    intro _ source i _ _ world lookup safe related
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.thread_progress tables related world rfl (fun eq => safe .refl (eq ▸ lookup))
  matchStep := by
    intro _ _ source i _ _ _ world lookup safe related step
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.thread_match tables related world rfl (fun eq => safe .refl (eq ▸ lookup)) step
  finish := by
    intro _ source _ _ _ _ _ _ related
    obtain ⟨n, v', run, values, _⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.finished_thread (s := source.state) related rfl
    exact ⟨n, v', source.state, run, values⟩

/-- When the target slot has returned, the source can discard its pending
administrative results and finish without changing the shared state. -/
theorem framed_finish {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) :
    (simulation (view := view) (owners := owners) (call := call) (tag := tag)
      (cell := cell) (loc := loc) (phase := phase) tables).FramedFinish := by
  intro _ source _ _ _ related _ targetAt lookup
  obtain ⟨n, v', run, _, final⟩ := Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.finished_thread (s := source.state)
    (related.2.2 _ _ _ targetAt lookup) rfl
  exact ⟨n, v', source.state, run, related.1, final⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
