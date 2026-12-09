module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open OpenCall (Program seq overwrite)

private def Head (program : Program) : Source.HeadRelation :=
  fun e s e' s' fs => OpenCall.Head program e s e' s' fs ∨ SuffixHead e s e' s' fs ∨ LoadHead e s e' s' fs

private theorem bounds (program : Program) : Source.HeadBounds (Head program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e s e' s' fs step
  rcases step with step | (step | step) | step
  · cases step with
    | pure pureRule =>
      cases pureRule with
      | callPS => exact Or.inr (.call _ _)
      | refPS => exact Or.inr (.ref _)
      | casePS => exact Or.inr (.caseE ..)
      | letPS result => exact Or.inl (.bind result)
    | write => exact Or.inr (.write _ _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write _ _)
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases step with
    | copyBind copy => exact Or.inl copy
    | derefPS => exact Or.inr (.deref _ _ _)

private theorem to_prim {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : Activation.Step program s e next s') :
    ∃ out, Source.PrimStep (Head program) e s out s' [] ∧ next = asThread out := by
  rcases step with ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ |
    ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ | ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inl rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inl rule)⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inr rule)⟩, rfl⟩

private theorem split_prim {program : Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (prim : Source.PrimStep (Head program) e s e' s' []) :
    Head program e s e' s' [] ∨
      ∃ frame a b, e = Source.Frame.fill frame a ∧ e' = Source.Frame.fill frame b ∧
        Source.PrimStep (Head program) a s b s' [] := by
  obtain ⟨frames, a, b, input, output, base⟩ := prim
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · cases input
    cases output
    exact Or.inl base
  · have fill (h : Source.Expr) :
        Source.fill (inner.concat frame) h = frame.fill (Source.fill inner h) := by
      rw [List.concat_eq_append]
      exact List.foldl_append
    exact Or.inr ⟨frame, Source.fill inner a, Source.fill inner b, input.trans (fill a),
      output.trans (fill b), ⟨inner, a, b, rfl, rfl, base⟩⟩

private theorem literal_head {program : Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (operands : ∀ frame hole, e = Source.Frame.fill frame hole → hole.toResult ≠ none)
    (prim : Source.PrimStep (Head program) e s e' s' []) : Head program e s e' s' [] := by
  rcases split_prim prim with base | ⟨frame, a, _, input, _, inner⟩
  · exact base
  · exact (operands frame a input (Source.prim_step_result_stuck (bounds program) inner)).elim

private theorem seq_inner {program : Program} {s s' : Sparse.State} {arg rest e' : Source.Expr}
    (running : arg.toResult = none) (prim : Source.PrimStep (Head program) (seq arg rest) s e' s' []) :
    ∃ out, Source.PrimStep (Head program) arg s out s' [] ∧ e' = seq out rest := by
  have h := (Source.prim_step_let_iff (bounds program) none arg rest e' s s' []).mp prim
  obtain ⟨out, _, step, eq⟩ := h.resolve_left (by simp [running])
  exact ⟨out, step, eq⟩

theorem let_step_inv {program : Program} {s s' : Sparse.State} {rest : Source.Expr} {next : Thread}
    (step : Activation.Step program s (seq (.val [.poison]) rest) next s') :
    next = asThread rest ∧ s' = s := by
  obtain ⟨out, prim, rfl⟩ := to_prim step
  have h := (Source.prim_step_let_iff (bounds program) none (.val [.poison]) rest out s s' []).mp prim
  rcases h with ⟨_, _, eq, state, _⟩ | ⟨_, noResult, _⟩
  · exact ⟨congrArg asThread eq, state⟩
  · cases noResult

theorem let_step {program : Program} (s : Sparse.State) (rest : Source.Expr) :
    Activation.Step program s (seq (.val [.poison]) rest) (asThread rest) s :=
  Or.inl ⟨rest, ⟨[], _, _, rfl, rfl, .pure (.letPS (r := .val [.poison]) rfl)⟩, rfl⟩

private theorem write_context {program : Program} {s s' : Sparse.State} {arg e' : Source.Expr}
    (nonPlace : ∀ p : Sparse.Place, arg ≠ .place p)
    (prim : Source.PrimStep (Head program) (.write arg (.val [.integer 0])) s e' s' []) :
    ∃ out, Source.PrimStep (Head program) arg s out s' [] ∧ e' = .write out (.val [.integer 0]) := by
  rcases split_prim prim with base | ⟨frame, a, b, input, output, step⟩
  · generalize eq : Expr.write arg (.val [.integer 0]) = redex at base
    rcases base with base | (base | base) | base
    · cases base with
      | pure rule => cases rule <;> contradiction
      | write => exact (nonPlace _ (Expr.write.inj eq).1).elim
    · cases base with
      | letPS => contradiction
      | headImpure exp _ =>
        cases exp with
        | writeBS => exact (nonPlace _ (Expr.write.inj eq).1).elim
        | deallocBS => contradiction
    · cases base with
      | letPS => contradiction
      | headImpure exp _ => cases exp; contradiction
    · cases base with
      | copyBind r => cases r <;> contradiction
      | derefPS => contradiction
  · cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at input
    · obtain ⟨rfl, rhs⟩ := input
      exact ⟨b, step, by simpa only [Source.Frame.fill, ← rhs] using output⟩
    · obtain ⟨_, rfl⟩ := input
      have impossible := Source.prim_step_result_stuck (bounds program) step
      cases impossible

private theorem deref_context {program : Program} {s s' : Sparse.State} {arg e' : Source.Expr}
    (nonValue : ∀ v : Sparse.Value, arg ≠ .val v)
    (prim : Source.PrimStep (Head program) (.deref arg 1) s e' s' []) :
    ∃ out, Source.PrimStep (Head program) arg s out s' [] ∧ e' = .deref out 1 := by
  rcases split_prim prim with base | ⟨frame, a, b, input, output, step⟩
  · generalize eq : Expr.deref arg 1 = redex at base
    rcases base with base | (base | base) | base
    · cases base with
      | pure rule => cases rule <;> contradiction
      | write => contradiction
    · cases base with
      | letPS => contradiction
      | headImpure exp _ => cases exp <;> contradiction
    · cases base with
      | letPS => contradiction
      | headImpure exp _ => cases exp; contradiction
    · cases base with
      | copyBind r => cases r <;> contradiction
      | derefPS => exact (nonValue _ (Expr.deref.inj eq).1).elim
  · cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.deref.injEq] at input
    obtain ⟨rfl, rfl⟩ := input
    exact ⟨b, step, output⟩

private theorem deref_result {program : Program} {s s' : Sparse.State} {v : Sparse.Value} {e' : Source.Expr}
    (prim : Source.PrimStep (Head program) (.deref (.val v) 1) s e' s' []) :
    ∃ loc tag, v = [.pointer loc tag] ∧ e' = .place ⟨loc, tag, 1⟩ ∧ s' = s := by
  have base := literal_head (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.deref.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    exact nofun) prim
  rcases base with base | (base | base) | base
  · cases base with
    | pure rule => cases rule
  · cases base with
    | headImpure exp _ => cases exp
  · cases base with
    | headImpure exp _ => cases exp
  · cases base with
    | derefPS => exact ⟨_, _, rfl, rfl, rfl⟩
    | copyBind rule => cases rule

theorem write_step_inv {program : Program} {s s' : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} {rest : Source.Expr} {next : Thread}
    (step : Activation.Step program s (seq (Callee.store p v) rest) next s') :
    next = .inl (seq (.val [.poison]) rest) ∧
      ∃ tree updated, s.blocks p.location.1 = some tree ∧
        ProtectedWrite.write tree s.calls p = some updated ∧
        s' = {overwrite s p.location v with blocks := replaceBlock s.blocks p.location.1 updated} := by
  obtain ⟨out, prim, rfl⟩ := to_prim step
  obtain ⟨rhs, h, rfl⟩ := seq_inner rfl prim
  have base := literal_head (by
    intro frame hole eq
    cases frame <;> simp only [Callee.store, Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at eq
    · obtain ⟨rfl, _⟩ := eq
      exact nofun
    · obtain ⟨_, rfl⟩ := eq
      exact nofun) h
  unfold Callee.store at base
  rcases base with base | (base | base) | base
  · cases base with
    | pure rule => cases rule
    | write _ _ lookup access => exact ⟨rfl, _, _, lookup, access, rfl⟩
  · cases base with
    | headImpure exp bor =>
      cases exp with
      | writeBS =>
        cases bor with
        | writeIS lookup access => exact ⟨rfl, _, _, lookup, access, rfl⟩
  · cases base with
    | headImpure exp _ => cases exp
  · cases base with
    | copyBind r => cases r

theorem free_step_inv {program : Program} {s s' : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {call : CallId} {next : Thread}
    (step : Activation.Step program s (freeThenExit loc tag call) next s') :
    next = .inl (afterFree call) ∧ s' = freeCell s loc := by
  obtain ⟨out, prim, rfl⟩ := to_prim step
  obtain ⟨rhs, h, rfl⟩ := seq_inner rfl prim
  have base := literal_head (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.free.injEq] at eq
    subst hole
    exact nofun) h
  rcases base with base | (base | base) | base
  · cases base with
    | pure rule => cases rule
  · cases base with
    | headImpure exp bor =>
      cases exp with
      | deallocBS => cases bor; exact ⟨rfl, rfl⟩
  · cases base with
    | headImpure exp _ => cases exp
  · cases base with
    | copyBind rule => cases rule

theorem exit_step_reduce {program : Program} {s s' : Sparse.State} {call : CallId} {next : Thread}
    (step : Activation.Step program s (Example18.exit call) next s') :
    Example18.Step s (Example18.exit call) next s' := by
  obtain ⟨out, prim, rfl⟩ := to_prim step
  obtain ⟨rhs, h, rfl⟩ := seq_inner rfl prim
  have base := literal_head (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.endCall.injEq] at eq
    subst hole
    exact nofun) h
  rcases base with base | (base | base) | base
  · cases base with
    | pure rule => cases rule
  · cases base with
    | headImpure exp _ => cases exp
  · exact ⟨_, ⟨[.letRhs none (.val [])], _, _, rfl, rfl, base⟩, rfl⟩
  · cases base with
    | copyBind rule => cases rule

theorem activation_step {program : Program} {s s' s'' : Sparse.State} {cell : Sparse.Place}
    {rest e : Source.Expr} {next other : Thread} {n : Nat}
    (shape : ActivationExpr cell rest (n + 1) (.inl e))
    (running : rest.toResult = none) (step : Activation.Step program s e next s') (planned : Activation.Step program s e other s'') :
    ActivationExpr cell rest n next ∧ next = other ∧ s' = s'' := by
  cases shape with
  | copy =>
    have invert {peer : Thread} {out : Sparse.State}
        (one : Activation.Step program s
          (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 0])) rest) peer out) :
        ∃ v, s.copy cell = some (v, out) ∧
          peer = .inl (seq (.write (.deref (.val v) 1) (.val [.integer 0])) rest) := by
      obtain ⟨_, prim, rfl⟩ := to_prim one
      obtain ⟨_, write, rfl⟩ := seq_inner rfl prim
      obtain ⟨_, deref, rfl⟩ := write_context (fun _ h => by cases h) write
      obtain ⟨_, copy, rfl⟩ := deref_context (fun _ h => by cases h) deref
      obtain ⟨v, ran, rfl, _⟩ := (Source.prim_step_copy_iff (bounds program) cell s out _ []).mp copy
      exact ⟨v, ran, rfl⟩
    obtain ⟨v, ran, rfl⟩ := invert step
    obtain ⟨v', ran', rfl⟩ := invert planned
    rw [ran] at ran'
    cases ran'
    exact ⟨.deref v, rfl, rfl⟩
  | deref v =>
    have invert {peer : Thread} {out : Sparse.State}
        (one : Activation.Step program s
          (seq (.write (.deref (.val v) 1) (.val [.integer 0])) rest) peer out) :
        ∃ loc tag, v = [.pointer loc tag] ∧
          peer = .inl (seq (Callee.store ⟨loc, tag, 1⟩ (.integer 0)) rest) ∧ out = s := by
      obtain ⟨_, prim, rfl⟩ := to_prim one
      obtain ⟨_, write, rfl⟩ := seq_inner rfl prim
      obtain ⟨_, deref, rfl⟩ := write_context (fun _ h => by cases h) write
      obtain ⟨loc, tag, value, rfl, rfl⟩ := deref_result deref
      exact ⟨loc, tag, value, rfl, rfl⟩
    obtain ⟨loc, tag, rfl, rfl, rfl⟩ := invert step
    obtain ⟨loc', tag', eq, rfl, rfl⟩ := invert planned
    cases eq
    exact ⟨.write ⟨loc, tag, 1⟩, rfl, rfl⟩
  | write p =>
    obtain ⟨rfl, tr, nextTr, found, write, rfl⟩ := write_step_inv step
    obtain ⟨rfl, tr', nextTr', found', write', rfl⟩ := write_step_inv planned
    rw [found] at found'
    cases found'
    rw [write] at write'
    cases write'
    exact ⟨.bind, rfl, rfl⟩
  | bind =>
    obtain ⟨rfl, rfl⟩ := let_step_inv step
    obtain ⟨rfl, rfl⟩ := let_step_inv planned
    simpa [asThread, running] using (ActivationExpr.done (cell := cell) (rest := rest))

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
