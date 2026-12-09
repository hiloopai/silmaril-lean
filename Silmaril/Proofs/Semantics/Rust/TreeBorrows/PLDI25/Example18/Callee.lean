module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
open OpenCall (Program ResultRel ScalarRel PreservesCaller seq callExpr overwrite)

theorem bounds (program : Program) : Source.HeadBounds (BodyHead program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e s e' s' spawned h
  rcases h with h | (h | h) | h
  · cases h with
    | pure h =>
      cases h with
      | callPS => exact Or.inr (.call _ _)
      | refPS => exact Or.inr (.ref _)
      | casePS => exact Or.inr (.caseE ..)
      | letPS res => exact Or.inl (.bind res)
    | write => exact Or.inr (.write _ _)
  · cases h with
    | letPS res => exact Or.inl (.bind res)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write _ _)
      | deallocBS => exact Or.inr (.free _)
  · cases h with
    | letPS res => exact Or.inl (.bind res)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases h with
    | copyBind step => exact Or.inl step
    | derefPS => exact Or.inr (.deref _ _ _)

theorem prim_iff {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread} :
    Activation.Step program s e next s' ↔
      ∃ e', Source.PrimStep (BodyHead program) e s e' s' [] ∧ next = asThread e' := by
  constructor
  · rintro (⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩ |
        ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩ | ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩)
    · exact ⟨out, ⟨k, a, b, h, j, Or.inl step⟩, rfl⟩
    · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inl step)⟩, rfl⟩
    · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inr step)⟩, rfl⟩
  · rintro ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩
    rcases step with step | step | step
    · exact Or.inl ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨out, ⟨k, a, b, h, j, step⟩, rfl⟩)

private theorem result_lookup (r : Source.Result) :
    Expr.toResult r.toExpr = some r := by cases r <;> rfl

private theorem literal_head {program : Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (operand : ∀ frame hole, e = Source.Frame.fill frame hole → hole.toResult ≠ none)
    (prim : Source.PrimStep (BodyHead program) e s e' s' []) : BodyHead program e s e' s' [] := by
  obtain ⟨frames, redex, reduct, input, output, base⟩ := prim
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · cases input
    cases output
    exact base
  · have fill : Source.fill (inner.concat frame) redex = frame.fill (Source.fill inner redex) := by
      rw [List.concat_eq_append]
      exact List.foldl_append
    rw [fill] at input
    have innerStep : Source.PrimStep (BodyHead program) (Source.fill inner redex) s
        (Source.fill inner reduct) s' [] := ⟨inner, _, _, rfl, rfl, base⟩
    exact (operand frame _ input (Source.prim_step_result_stuck (bounds program) innerStep)).elim

private theorem head_prim {program : Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (step : OpenCall.Head program e s e' s' []) : Source.PrimStep (BodyHead program) e s e' s' [] :=
  ⟨[], e, e', rfl, rfl, Or.inl step⟩

private theorem under_seq {program : Program} {s s' : Sparse.State} {e e' rest : Source.Expr}
    (prim : Source.PrimStep (BodyHead program) e s e' s' []) :
    Source.PrimStep (BodyHead program) (seq e rest) s (seq e' rest) s' [] :=
  (Source.prim_step_let_iff (bounds program) none e rest (seq e' rest) s s' []).mpr
    (Or.inr ⟨e', Source.prim_step_result_stuck (bounds program) prim, prim, rfl⟩)

private theorem let_prim {program : Program} {s : Sparse.State} {r : Source.Result} {rest : Source.Expr} :
    Source.PrimStep (BodyHead program) (seq r.toExpr rest) s rest s [] :=
  head_prim (.pure (.letPS (result_lookup r)))

private theorem let_inv {program : Program} {s s' : Sparse.State} {r : Source.Result}
    {rest e' : Source.Expr} (prim : Source.PrimStep (BodyHead program) (seq r.toExpr rest) s e' s' []) :
    e' = rest ∧ s' = s := by
  rcases (Source.prim_step_let_iff (bounds program) none r.toExpr rest e' s s' []).mp prim with
    ⟨_, _, eq, same, _⟩ | ⟨_, notResult, _, _⟩
  · exact ⟨eq, same⟩
  · rw [result_lookup] at notResult
    cases notResult

theorem call_inv {program : Program} {s s' : Sparse.State} {name : String} {arg : Source.Result}
    {e' : Source.Expr} (prim : Source.PrimStep (BodyHead program) (callExpr name arg) s e' s' []) :
    ∃ fn, program name = some fn ∧ e' = fn.apply arg ∧ s' = s := by
  have h := literal_head (e := callExpr name arg) (by
    intro frame hole eq
    cases frame <;> simp only [callExpr, Source.Frame.fill, reduceCtorEq, Expr.call.injEq] at eq
    · obtain ⟨rfl, _⟩ := eq
      exact nofun
    · obtain ⟨_, rfl⟩ := eq
      rw [result_lookup]
      simp) prim
  generalize eq : callExpr name arg = e at h
  rcases h with h | (h | h) | h
  · cases h with
    | pure h =>
      cases h with
      | callPS look =>
        simp only [callExpr, Expr.call.injEq, Expr.val.injEq, List.cons.injEq,
          Sparse.Scalar.function.injEq, and_true] at eq
        obtain ⟨rfl, args⟩ := eq
        have same := congrArg Expr.toResult args
        rw [result_lookup, result_lookup] at same
        cases same
        exact ⟨_, look, rfl, rfl⟩
      | letPS _ | casePS | refPS => contradiction
    | write => contradiction
  · cases h with
    | letPS => contradiction
    | headImpure hx _ => cases hx <;> contradiction
  · cases h with
    | letPS => contradiction
    | headImpure hx _ => cases hx <;> contradiction
  · cases h with
    | copyBind h => cases h <;> contradiction
    | derefPS => contradiction

theorem step_running {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : Activation.Step program s e next s') : e.toResult = none := by
  obtain ⟨_, prim, _⟩ := prim_iff.mp step
  exact Source.prim_step_result_stuck (bounds program) prim

theorem let_rhs_step_iff {program : Program} {s s' : Sparse.State} {rhs rest : Source.Expr}
    {binder : Option String} {next : Thread} (running : rhs.toResult = none) :
    Activation.Step program s (.letE binder rhs rest) next s' ↔
      ∃ out : Source.Expr, Activation.Step program s rhs (asThread out) s' ∧
        next = asThread (.letE binder out rest) := by
  constructor
  · intro step
    obtain ⟨whole, prim, rfl⟩ := prim_iff.mp step
    rcases (Source.prim_step_let_iff (bounds program) binder rhs rest whole s s' []).mp prim with
      ⟨r, impossible, _⟩ | ⟨out, _, inner, rfl⟩
    · rw [running] at impossible
      cases impossible
    · exact ⟨out, prim_iff.mpr ⟨_, inner, rfl⟩, rfl⟩
  · rintro ⟨out, inner, rfl⟩
    obtain ⟨body, prim, same⟩ := prim_iff.mp inner
    have code (e : Source.Expr) : Sum.elim id Result.toExpr (asThread e) = e := by cases e <;> rfl
    have eq := congrArg (Sum.elim id Result.toExpr) same
    rw [code, code] at eq
    subst body
    exact prim_iff.mpr ⟨_, (Source.prim_step_let_iff (bounds program) binder rhs rest _ s s' []).mpr
      (.inr ⟨out, running, prim, rfl⟩), rfl⟩

theorem running_let_step_iff {program : Program} {s s' : Sparse.State} {rhs out rest : Source.Expr}
    {binder : Option String} {next : Thread} (running : rhs.toResult = none)
    (shape : ∀ {s s' next}, Activation.Step program s rhs next s' → next = asThread out) :
    Activation.Step program s (.letE binder rhs rest) next s' ↔
      next = asThread (.letE binder out rest) ∧ Activation.Step program s rhs (asThread out) s' := by
  rw [let_rhs_step_iff running]
  constructor
  · rintro ⟨body, edge, rfl⟩
    have toCode (e : Source.Expr) : Sum.elim id Result.toExpr (asThread e) = e := by cases e <;> rfl
    have same := congrArg (Sum.elim id Result.toExpr) (shape edge)
    rw [toCode, toCode] at same
    subst body
    exact ⟨rfl, edge⟩
  · rintro ⟨rfl, edge⟩
    exact ⟨out, edge, rfl⟩

theorem call_let_step_iff {program : Program} {s s' : Sparse.State} {name : String}
    {arg : Source.Result} {binder : Option String} {rest : Source.Expr} {next : Thread} :
    Activation.Step program s (.letE binder (callExpr name arg) rest) next s' ↔
      ∃ fn, program name = some fn ∧ next = asThread (.letE binder (fn.apply arg) rest) ∧ s' = s := by
  constructor
  · intro step
    obtain ⟨out, prim, rfl⟩ := prim_iff.mp step
    rcases (Source.prim_step_let_iff (bounds program) binder _ rest out s s' []).mp prim with
      ⟨_, impossible, _⟩ | ⟨_, _, inner, rfl⟩
    · cases impossible
    · obtain ⟨fn, found, rfl, rfl⟩ := call_inv inner
      exact ⟨fn, found, rfl, rfl⟩
  · rintro ⟨fn, found, rfl, rfl⟩
    exact Or.inl ⟨_, ⟨[.letRhs binder rest], _, _, rfl, rfl, .pure (.callPS found)⟩, rfl⟩

private theorem end_call_head {program : Program} {s s' : Sparse.State} {call : CallId}
    {out : Source.Expr}
    (step : Source.PrimStep (BodyHead program) (.endCall (.val [.callId call])) s out s' []) :
    BaseStep (.endCall (.val [.callId call])) s out s' [] := by
  have head := literal_head (e := .endCall (.val [.callId call])) (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.endCall.injEq] at eq
    subst hole
    exact nofun) step
  generalize eq : (.endCall (.val [.callId call]) : Source.Expr) = e at head
  rcases head with h | (h | h) | h
  · cases h with
    | pure h => cases h <;> contradiction
    | write => contradiction
  · cases h with
    | letPS => contradiction
    | headImpure expr _ => cases expr <;> contradiction
  · exact eq.symm ▸ h
  · cases h with
    | copyBind h => cases h <;> contradiction
    | derefPS => contradiction

/-- Lift or invert the actual EndCall under an anonymous let in the installed
runtime. The reduct binds the physical poison result at the original tail. -/
theorem literal_end_call_iff {program : Program} {s s' : Sparse.State} {call : CallId}
    {tail : Source.Expr} {next : Thread} :
    Activation.Step program s (seq (.endCall (.val [.callId call])) tail) next s' ↔
      SuffixStep s (exit call) (.inl afterExit) s' ∧ next = .inl (seq (.val [.poison]) tail) := by
  constructor
  · intro actual
    obtain ⟨out, inner, rfl⟩ := (let_rhs_step_iff rfl).mp actual
    obtain ⟨code, prim, eq⟩ := prim_iff.mp inner
    have threadExpr (e : Source.Expr) : (asThread e).elim id Result.toExpr = e := by cases e <;> rfl
    have same := congrArg (Sum.elim id Result.toExpr) eq
    rw [threadExpr, threadExpr] at same
    subst code
    have head := end_call_head prim
    have poison : out = .val [.poison] := by
      cases head with
      | headImpure h _ => cases h; rfl
    subst out
    exact ⟨⟨afterExit, ⟨[.letRhs none (.val [])], _, _, rfl, rfl, .inr head⟩, rfl⟩, rfl⟩
  · rintro ⟨actual, rfl⟩
    obtain ⟨_, plan, blocks, live, cover, run, nextState⟩ :=
      step_exit_iff.mp (suffix_step_exit_iff.mp actual)
    subst s'
    have base : BaseStep (.endCall (.val [.callId call])) s (.val [.poison])
        {s with blocks, calls := s.calls.filter (· != call)} [] :=
      .headImpure (.endCallBS _) (.endCallIS live cover run)
    exact prim_iff.mpr ⟨_, under_seq ⟨[], _, _, rfl, rfl, .inr (.inl (.inr base))⟩, rfl⟩


theorem result_let_step_iff {program : Program} {s s' : Sparse.State} {r : Source.Result}
    {binder : Option String} {rest : Source.Expr} {next : Thread} :
    Activation.Step program s (.letE binder r.toExpr rest) next s' ↔
      next = asThread (rest.bindResult binder r) ∧ s' = s := by
  constructor
  · intro step
    obtain ⟨out, prim, rfl⟩ := prim_iff.mp step
    rcases (Source.prim_step_let_iff (bounds program) binder _ rest out s s' []).mp prim with
      ⟨res, found, eq, state, _⟩ | ⟨_, impossible, _⟩
    · rw [result_lookup] at found
      cases found
      exact ⟨congrArg asThread eq, state⟩
    · rw [result_lookup] at impossible
      cases impossible
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨_, ⟨[], _, _, rfl, rfl, .pure (.letPS (result_lookup _))⟩, rfl⟩

private theorem store_inv {program : Program} {s s' : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    {tree : Sparse.Tree} {e' : Source.Expr}
    (look : s.blocks p.location.1 = some tree)
    (fixed : ProtectedWrite.write tree s.calls p = some tree)
    (prim : Source.PrimStep (BodyHead program) (store p v) s e' s' []) :
    e' = .val [.poison] ∧ s' = overwrite s p.location v := by
  have sameBlock : replaceBlock s.blocks p.location.1 tree = s.blocks := by
    funext b
    by_cases same : b = p.location.1 <;> simp [replaceBlock, same, look]
  have h := literal_head (e := store p v) (by
    intro frame hole eq
    cases frame <;> simp only [store, Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at eq
    · obtain ⟨rfl, _⟩ := eq
      exact nofun
    · obtain ⟨_, rfl⟩ := eq
      exact nofun) prim
  rcases h with h | (h | h) | h
  · unfold store at h
    cases h with
    | pure h => cases h
    | write _ _ lookup access =>
      rw [look] at lookup
      cases lookup
      rw [fixed] at access
      cases access
      simp [sameBlock, overwrite]
  · unfold store at h
    cases h with
    | headImpure exp bor =>
      cases exp with
      | writeBS =>
        cases bor with
        | writeIS lookup access =>
          rw [look] at lookup
          cases lookup
          rw [fixed] at access
          cases access
          simp [sameBlock, overwrite]
          rfl
  · unfold store at h
    cases h with
    | headImpure exp _ => cases exp
  · unfold store at h
    cases h with
    | copyBind step => cases step

-- Framing the admitted writes.

theorem keep_pure (view : HeapletView) (owners : CallMap) (loc : Location)
    (t s : Sparse.State) : PreservesCaller view owners loc t s t s :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

private theorem store_pair {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {p : Sparse.Place}
    {vt vs : Sparse.Scalar}
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (allow : allowed p) (values : scalarRel vt vs) :
    Source.PrimStep (BodyHead programT) (store p vt) t (.val [.poison]) (overwrite t p.location vt) [] ∧
    Source.PrimStep (BodyHead programS) (store p vs) s (.val [.poison]) (overwrite s p.location vs) [] ∧
    World allowed scalarRel view owners call tag cell loc phase
      (overwrite t p.location vt) (overwrite s p.location vs) ∧
    PreservesCaller view owners loc t s (overwrite t p.location vt) (overwrite s p.location vs) := by
  obtain ⟨size, offSite, writable, allocatedT, allocatedS, ⟨treeT, blockT, writeT⟩, ⟨treeS, blockS, writeS⟩⟩ :=
    world.writes p allow
  obtain ⟨_, heapT⟩ := Option.isSome_iff_exists.mp allocatedT
  obtain ⟨_, heapS⟩ := Option.isSome_iff_exists.mp allocatedS
  obtain ⟨headT, headS, framed, kept⟩ := OpenCall.public_head_match
    (targetProgram := programT) (sourceProgram := programS)
    (.write size offSite writable heapT heapS blockT blockS writeT writeS values) world.framed
  refine ⟨head_prim headT, head_prim headS, ⟨framed, ?_⟩, kept⟩
  intro q hq
  have before := world.writes q hq
  exact { before with
    allocatedT := (kept.targetDomain q.location).trans before.allocatedT
    allocatedS := (kept.sourceDomain q.location).trans before.allocatedS }

-- Body matching gives expression traces, which can be used inside or outside
-- the caller's let without treating an intermediate result as a running slot.

theorem body_progress {program : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS : Source.Expr} {t s : Sparse.State}
    (related : Body allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (running : eT.toResult = none) :
    ∃ e' t', Source.PrimStep (BodyHead program) eT t e' t' [] := by
  induction related with
  | ret h => rw [result_lookup] at running; contradiction
  | store allowed values _ _ =>
    obtain ⟨step, _, _, _⟩ := store_pair (programT := program) (programS := program) world allowed values
    exact ⟨_, _, under_seq step⟩
  | targetLet => exact ⟨_, _, let_prim⟩
  | sourceLet _ ih => exact ih running

theorem body_finish {program : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {eT eS : Source.Expr} {s : Sparse.State}
    {rt : Source.Result}
    (related : Body allowed scalarRel resultRel eT eS) (returns : eT.toResult = some rt) :
    ∃ n rs, Source.Steps (BodyHead program) n eS s rs.toExpr s ∧ resultRel rt rs := by
  induction related with
  | ret rel =>
    rw [result_lookup] at returns
    cases returns
    exact ⟨0, _, ⟨rfl, rfl⟩, rel⟩
  | store => cases returns
  | targetLet => cases returns
  | sourceLet _ ih =>
    obtain ⟨n, rs, run, rel⟩ := ih returns
    exact ⟨n + 1, rs, ⟨_, _, let_prim, run⟩, rel⟩

private theorem drop_let_rank (r : Source.Result) (rest : Source.Expr) :
    exprRank rest < exprRank (seq r.toExpr rest) := by
  rw [show exprRank (seq r.toExpr rest) = exprRank r.toExpr + exprRank rest + 1 from
    exprRank.eq_1 _ _ _]
  omega

private theorem body_match {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS e' : Source.Expr} {t s t' : Sparse.State}
    (related : Body allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (step : Source.PrimStep (BodyHead programT) eT t e' t' []) :
    ∃ n peer s', Source.Steps (BodyHead programS) n eS s peer s' ∧
      Body allowed scalarRel resultRel e' peer ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' ∧ exprRank e' < exprRank eT ∧ Effect allowed t s t' s' := by
  induction related with
  | ret => exact (by
      have stuck := Source.prim_step_result_stuck (bounds programT) step
      rw [result_lookup] at stuck
      contradiction)
  | @store p vt vs et es allow values tail _ =>
    have inverted := (Source.prim_step_let_iff (bounds programT) none (store p vt) et e' t t' []).mp step
    obtain ⟨mid, _, action, rfl⟩ := inverted.resolve_left (by rintro ⟨_, impossible, _⟩; cases impossible)
    obtain ⟨tree, lookup, fixed⟩ := (world.writes p allow).treeT
    obtain ⟨rfl, rfl⟩ := store_inv lookup fixed action
    obtain ⟨_, stepS, framed, kept⟩ := store_pair (programT := programT) (programS := programS) world allow values
    exact ⟨1, seq (.val [.poison]) es, overwrite s p.location vs,
      ⟨_, _, under_seq stepS, ⟨rfl, rfl⟩⟩,
      .targetLet (r := .val [.poison]) (.sourceLet (r := .val [.poison]) tail),
      framed, kept, by simp [seq, exprRank.eq_1, store, exprRank.eq_2, exprRank], .write allow⟩
  | @targetLet r et es tail _ =>
    obtain ⟨nextEq, stateEq⟩ := let_inv step
    subst e'
    subst t'
    exact ⟨0, es, s, ⟨rfl, rfl⟩, tail, world, keep_pure view owners loc t s, drop_let_rank r et, .pure⟩
  | sourceLet _ ih =>
    obtain ⟨n, peer, s', run, next, framed, kept, smaller, effect⟩ := ih step
    exact ⟨n + 1, peer, s', ⟨_, _, let_prim, run⟩, next, framed, kept, smaller, effect⟩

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
      PreservesCaller view owners loc t s t' s' ∧ exprRank e' < exprRank eT := by
  obtain ⟨n, peer, s', run, next, held, kept, rank, _⟩ := body_match (programS := programS) related world step
  exact ⟨n, peer, s', run, next, held, kept, rank⟩

private theorem plain_steps {program : Program} {n : Nat} {e last : Source.Expr}
    {s s' : Sparse.State} (run : Source.Steps (BodyHead program) n e s last s') :
    Concurrent.LocalSteps (Activation.Step program) n (asThread e) s (asThread last) s' := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .refl
  | succ n ih =>
    obtain ⟨e', mid, prim, tail⟩ := run
    have active := Source.prim_step_result_stuck (bounds program) prim
    rw [asThread, active]
    exact .cons (prim_iff.mpr ⟨e', prim, rfl⟩) (ih tail)

private theorem bound_steps {program : Program} {n : Nat} {e last rest : Source.Expr}
    {s s' : Sparse.State} (run : Source.Steps (BodyHead program) n e s last s') :
    Concurrent.LocalSteps (Activation.Step program) n (.inl (seq e rest)) s (.inl (seq last rest)) s' := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .refl
  | succ n ih =>
    obtain ⟨e', mid, prim, tail⟩ := run
    exact .cons (prim_iff.mpr ⟨seq e' rest, under_seq prim, rfl⟩) (ih tail)

private theorem bound_finish {program : Program} {n : Nat} {e rest : Source.Expr}
    {s s' : Sparse.State} {r : Source.Result} (run : Source.Steps (BodyHead program) n e s r.toExpr s') :
    Concurrent.LocalSteps (Activation.Step program) (1 + n) (.inl (seq e rest)) s (asThread rest) s' := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .cons (prim_iff.mpr ⟨rest, let_prim, rfl⟩) .refl
  | succ n ih =>
    obtain ⟨e', mid, prim, tail⟩ := run
    exact .cons (prim_iff.mpr ⟨seq e' rest, under_seq prim, rfl⟩) (ih tail)

private theorem expr_of_result {e : Source.Expr} {r : Source.Result}
    (lookup : e.toResult = some r) : e = r.toExpr := by
  cases e <;> cases lookup <;> rfl

private theorem call_seq_inv {program : Program} {s s' : Sparse.State} {name : String} {arg : Source.Result}
    {e' rest : Source.Expr} (prim : Source.PrimStep (BodyHead program) (seq (callExpr name arg) rest) s e' s' []) :
    ∃ fn, program name = some fn ∧ e' = seq (fn.apply arg) rest ∧ s' = s := by
  have inv := (Source.prim_step_let_iff (bounds program) none (callExpr name arg) rest e' s s' []).mp prim
  obtain ⟨out, _, call, rfl⟩ := inv.resolve_left (by rintro ⟨_, h, _⟩; cases h)
  obtain ⟨fn, found, rfl, rfl⟩ := call_inv call
  exact ⟨fn, found, rfl, rfl⟩

private theorem relate_dispatch {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {name : String} {argT argS : Source.Result}
    {s : Sparse.State} {restS : Source.Expr}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) (args : resultRel argT argS)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq (callExpr name argS) restS)) :
    ∃ fnT fnS, programT name = some fnT ∧ programS name = some fnS ∧
      Body allowed scalarRel resultRel (fnT.apply argT) (fnS.apply argS) := by
  obtain ⟨_, _, stepS⟩ := sourceReady
  obtain ⟨_, prim, _⟩ := prim_iff.mp stepS
  obtain ⟨fnS, foundS, _, _⟩ := call_seq_inv prim
  obtain ⟨fnT, foundT, bodies⟩ := tables name fnS foundS
  exact ⟨fnT, fnS, foundT, foundS, bodies argT argS args⟩

theorem installed_progress {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT : Source.Expr} {t s : Sparse.State}
    (pending : Installed programT programS allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
 :
    Concurrent.Reducible (Activation.Step programT) t (seq eT restT) := by
  cases pending with
  | call _ foundT _ _ =>
    exact ⟨_, t, prim_iff.mpr ⟨_, under_seq (head_prim (.pure (.callPS foundT))), rfl⟩⟩
  | body related =>
    cases h : eT.toResult with
    | none =>
      obtain ⟨out, t', step⟩ := body_progress (program := programT) related world h
      exact ⟨_, t', prim_iff.mpr ⟨seq out restT, under_seq step, rfl⟩⟩
    | some rt =>
      have eq := expr_of_result h
      subst eT
      exact ⟨_, _, prim_iff.mpr ⟨restT, let_prim, rfl⟩⟩

theorem installed_step_effect {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s t' : Sparse.State} {next : Thread}
    (pending : Installed programT programS allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)

    (targetStep : Activation.Step programT t (seq eT restT) next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step programS) n (.inl (seq eS restS)) s peer s' ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' ∧
      CallNextUsing (Installed programT programS allowed scalarRel resultRel) resultRel restT restS next peer ∧
      (n = 0 → rank next < rank (.inl (seq eT restT))) ∧ Effect allowed t s t' s' := by
  obtain ⟨out, step, rfl⟩ := prim_iff.mp targetStep
  cases pending with
  | @call name argT argS fnT fnS _ foundT foundS bodies =>
    obtain ⟨_, actual, nextEq, sameState⟩ := call_seq_inv step
    subst out
    subst t'
    rw [foundT] at actual
    cases actual
    have sourceStep := under_seq (head_prim (.pure (.callPS (arg := argS) foundS))) (rest := restS) (s := s)
    exact ⟨1, _, s, .cons (prim_iff.mpr ⟨_, sourceStep, rfl⟩) .refl, world, keep_pure view owners loc _ s,
      .pending (.body bodies), nofun, .pure⟩
  | body related =>
    rcases (Source.prim_step_let_iff (bounds programT) none eT restT out t t' []).mp step with
      ⟨rt, returned, outEq, stateEq, _⟩ | ⟨nextT, _, inner, rfl⟩
    · subst out
      subst t'
      obtain ⟨n, rs, run, returns⟩ := body_finish (program := programS) related returned
      exact ⟨1 + n, asThread restS, s, bound_finish run, world, keep_pure view owners loc t s,
        .resumed returns, fun h => (by omega : False).elim, .pure⟩
    · obtain ⟨n, nextS, s', run, nextRel, nextWorld, kept, smaller, effect⟩ :=
        body_match (programS := programS) related world inner
      refine ⟨n, _, s', bound_steps run, nextWorld, kept, .pending (.body nextRel), ?_, effect⟩
      intro _
      change exprRank (seq nextT restT) < exprRank (seq eT restT)
      simp only [seq, exprRank.eq_1]
      omega

private theorem installed_of_ready {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {eT eS restS : Source.Expr} {s : Sparse.State}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (ready : Concurrent.Reducible (Activation.Step programS) s (seq eS restS)) :
    Installed programT programS allowed scalarRel resultRel eT eS := by
  cases pending with
  | call args =>
    obtain ⟨_, _, foundT, foundS, body⟩ := relate_dispatch tables args ready
    exact .call args foundT foundS body
  | body body => exact .body body

theorem framed_callee_progress {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s : Sparse.State}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq eS restS)) :
    Concurrent.Reducible (Activation.Step programT) t (seq eT restT) :=
  installed_progress (installed_of_ready tables pending sourceReady) world

theorem framed_callee_step_effect {programT programS : Program} {allowed : Sparse.Place → Prop}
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
      (n = 0 → rank next < rank (.inl (seq eT restT))) ∧ Effect allowed t s t' s' := by
  obtain ⟨n, peer, next, run, held, kept, residual, rank, effect⟩ :=
    installed_step_effect (installed_of_ready tables pending sourceReady) world targetStep
  refine ⟨n, peer, next, run, held, kept, ?_, rank, effect⟩
  cases residual with
  | pending pending =>
    cases pending with
    | call args _ _ _ => exact .pending (.call args)
    | body body => exact .pending (.body body)
  | resumed result => exact .resumed result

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
      (n = 0 → rank next < rank (.inl (seq eT restT))) := by
  obtain ⟨n, peer, s', run, framed, kept, residual, smaller, _⟩ :=
    framed_callee_step_effect tables pending world sourceReady targetStep
  exact ⟨n, peer, s', run, framed, kept, residual, smaller⟩

private theorem append_steps {program : Program} {n m : Nat}
    {start mid last : Source.Expr} {s s' s'' : Sparse.State}
    (first : Source.Steps (BodyHead program) n start s mid s')
    (next : Source.Steps (BodyHead program) m mid s' last s'') :
    Source.Steps (BodyHead program) (m + n) start s last s'' := by
  induction n generalizing start s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := first
    exact next
  | succ n ih =>
    obtain ⟨out, state, step, tail⟩ := first
    exact ⟨out, state, step, ih tail⟩

theorem keep_trans {view : HeapletView} {owners : CallMap} {loc : Location}
    {t s t' s' t'' s'' : Sparse.State}
    (first : PreservesCaller view owners loc t s t' s')
    (next : PreservesCaller view owners loc t' s' t'' s'') :
    PreservesCaller view owners loc t s t'' s'' :=
  ⟨fun l h => ⟨(next.heaplets l h).1.trans (first.heaplets l h).1,
    (next.heaplets l h).2.trans (first.heaplets l h).2⟩,
    fun l => (next.targetDomain l).trans (first.targetDomain l),
    fun l => (next.sourceDomain l).trans (first.sourceDomain l),
    next.targetBlocks.trans first.targetBlocks, next.sourceBlocks.trans first.sourceBlocks⟩

private theorem complete_body {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS : Source.Expr} {t s : Sparse.State}
    (related : Body allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s) :
    ∃ nT nS rt rs t' s', Source.Steps (BodyHead programT) nT eT t rt.toExpr t' ∧
      Source.Steps (BodyHead programS) nS eS s rs.toExpr s' ∧ resultRel rt rs ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' := by
  cases h : eT.toResult with
  | some r =>
    obtain ⟨n, rs, run, values⟩ := body_finish (program := programS) related h
    exact ⟨0, n, r, rs, t, s, ⟨expr_of_result h, rfl⟩, run, values, world, keep_pure view owners loc t s⟩
  | none =>
    obtain ⟨nextT, t', step⟩ := body_progress (program := programT) related world h
    obtain ⟨n, nextS, s', run, residual, nextWorld, kept, smaller, _⟩ :=
      body_match (programS := programS) related world step
    obtain ⟨nT, nS, rt, rs, lastT, lastS, finishT, finishS, values, lastWorld, lastKept⟩ :=
      complete_body (programT := programT) (programS := programS) residual nextWorld
    exact ⟨nT + 1, nS + n, rt, rs, lastT, lastS, ⟨nextT, t', step, finishT⟩,
      append_steps run finishS, values, lastWorld, keep_trans kept lastKept⟩
termination_by exprRank eT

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
      PreservesCaller view owners loc t s t' s' := by
  obtain ⟨fnS, lookupS⟩ := installed
  obtain ⟨fnT, lookupT, bodies⟩ := tables name fnS lookupS
  obtain ⟨nT, nS, rt, rs, t', s', runT, runS, values, world', kept⟩ :=
    complete_body (programT := programT) (programS := programS) (bodies argT argS args) world
  refine ⟨t', s', rt, rs, ⟨⟨(1 + nT) + 1, by omega, ?_⟩, ⟨(1 + nS) + 1, by omega, ?_⟩⟩,
    values, world', kept⟩
  · exact .cons (prim_iff.mpr ⟨_, under_seq (head_prim (.pure (.callPS lookupT))), rfl⟩) (bound_finish runT)
  · exact .cons (prim_iff.mpr ⟨_, under_seq (head_prim (.pure (.callPS lookupS))), rfl⟩) (bound_finish runS)

-- Package the same matches as an actual fixed-pool LocalSimulation when the
-- continuations also belong to the admitted grammar.

private theorem rank_of_expr (e : Source.Expr) : rank (asThread e) = exprRank e := by
  cases e <;> rfl

theorem thread_progress {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {t s : Sparse.State} {target source : Thread} {e : Source.Expr}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (related : ThreadRel allowed scalarRel resultRel target source)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (running : target = .inl e)
    (sourceReady : ∀ {es}, source = .inl es → Concurrent.Reducible (Activation.Step programS) s es) :
    Concurrent.Reducible (Activation.Step programT) t e := by
  cases related with
  | @body eT eS body =>
    cases h : eT.toResult with
    | none =>
      have same : eT = e := Sum.inl.inj (by simpa only [asThread, h] using running)
      obtain ⟨out, t', step⟩ := body_progress (program := programT) body world h
      subst e
      exact ⟨_, t', prim_iff.mpr ⟨out, step, rfl⟩⟩
    | some r => simp [asThread, h] at running
  | bound pending _ =>
    cases running
    exact framed_callee_progress tables pending world (sourceReady rfl)

theorem thread_match {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {t s t' : Sparse.State} {target source next : Thread} {e : Source.Expr}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (related : ThreadRel allowed scalarRel resultRel target source)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (running : target = .inl e)
    (sourceReady : ∀ {es}, source = .inl es → Concurrent.Reducible (Activation.Step programS) s es)
    (step : Activation.Step programT t e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step programS) n source s peer s' ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      ThreadRel allowed scalarRel resultRel next peer ∧ (n = 0 → rank next < rank target) := by
  cases related with
  | @body eT eS body =>
    cases h : eT.toResult with
    | none =>
      have same : eT = e := Sum.inl.inj (by simpa only [asThread, h] using running)
      subst e
      obtain ⟨out, prim, rfl⟩ := prim_iff.mp step
      obtain ⟨n, peer, s', run, residual, world', _, lt, _⟩ :=
        body_match (programS := programS) body world prim
      exact ⟨n, _, s', plain_steps run, world', .body residual, fun _ => by simpa only [rank_of_expr] using lt⟩
    | some r => simp [asThread, h] at running
  | bound pending continuations =>
    cases running
    obtain ⟨n, peer, s', run, world', _, residual, lt⟩ :=
      framed_callee_step tables pending world (sourceReady rfl) step
    refine ⟨n, peer, s', run, world', ?_, lt⟩
    cases residual with
    | pending ready => exact .bound ready continuations
    | resumed _ => exact .body continuations

theorem finished_thread {program : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {s : Sparse.State}
    {target source : Thread} {v : Source.Result}
    (related : ThreadRel allowed scalarRel resultRel target source)
    (finished : target = .inr v) :
    ∃ n v', Concurrent.LocalSteps (Activation.Step program) n source s (.inr v') s ∧
      resultRel v v' ∧ ThreadRel allowed scalarRel resultRel (.inr v) (.inr v') := by
  cases related with
  | @body eT eS body =>
    have returns : eT.toResult = some v := by
      cases h : eT.toResult with
      | none => simp [asThread, h] at finished
      | some r =>
        have eq : r = v := Sum.inr.inj (by simpa only [asThread, h] using finished)
        rw [eq]
    obtain ⟨n, v', run, values⟩ := body_finish (program := program) body returns
    have shape (r : Source.Result) : asThread r.toExpr = .inr r := by simp [asThread, result_lookup]
    exact ⟨n, v', by simpa only [shape] using plain_steps run, values,
      by simpa only [shape] using (ThreadRel.body (.ret values) : ThreadRel allowed scalarRel resultRel _ _)⟩
  | bound => cases finished

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
