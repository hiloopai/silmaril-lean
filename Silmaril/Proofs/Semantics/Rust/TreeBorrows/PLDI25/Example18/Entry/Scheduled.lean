module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

private theorem summarize {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (step : Head program e s e' s' spawned) :
    Source.HeadEnvelope e s e' s' spawned := by
  rcases step with step | (step | step) | step
  · cases step with
    | alloc => exact Or.inr (.alloc _)
    | entry step =>
      cases step with
      | initCallIS => exact Or.inr .initCall
      | retagIS => exact Or.inr (.retag ..)
      | copyBind step => exact Or.inl step
      | openCall step =>
        cases step with
        | pure rule =>
          cases rule with
          | callPS => exact Or.inr (.call ..)
          | refPS => exact Or.inr (.ref _)
          | casePS => exact Or.inr (.caseE ..)
          | letPS result => exact Or.inl (.bind result)
        | write => exact Or.inr (.write ..)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write ..)
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases step with
    | copyBind rule => exact Or.inl rule
    | derefPS => exact Or.inr (.deref ..)

theorem bounds (program : OpenCall.Program) : Source.HeadBounds (Head program) :=
  ⟨fun step => Or.inr (Or.inr (.copyBind step)), summarize⟩

theorem running_primitive {program : OpenCall.Program} {e out : Source.Expr}
    {s next : Sparse.State} (step : Source.PrimStep (Head program) e s out next []) : e.toResult = none :=
  Source.prim_step_result_stuck (bounds program) step

theorem case_ready {program : OpenCall.Program} {s : Sparse.State} {v : Sparse.Scalar}
    {branches : List Source.Expr}
    (ready : Concurrent.Reducible (Step program) s (.caseE (.val [v]) branches)) :
    ∃ i, v = .integer i ∧ 0 ≤ i ∧ ∃ out, branches[i.toNat]? = some out := by
  obtain ⟨_, _, _, ⟨frames, redex, out, input, _, rule⟩, _⟩ := ready
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · change .caseE (.val [v]) branches = redex at input
    subst redex
    rcases rule with rule | (rule | rule) | rule
    · cases rule with
      | entry entry =>
        cases entry with
        | copyBind copy => cases copy
        | openCall call =>
          cases call with
          | pure pure =>
            cases pure with
            | casePS nonnegative branch => exact ⟨_, rfl, nonnegative, _, branch⟩
    · cases rule with | headImpure effect _ => cases effect
    · cases rule with | headImpure effect _ => cases effect
    · cases rule with | copyBind copy => cases copy
  · have step : Source.PrimStep (Head program) (Source.fill inner redex) s
        (Source.fill inner out) _ [] := ⟨inner, _, _, rfl, rfl, rule⟩
    have running := Source.prim_step_result_stuck (bounds program) step
    simp only [List.concat_eq_append, Source.fill, List.foldl_append, List.foldl_cons, List.foldl_nil] at input
    cases frame <;> simp only [Source.Frame.fill, Expr.caseE.injEq] at input
    all_goals try contradiction
    have eq : (.val [v] : Source.Expr) = Source.fill inner redex := input.1
    rw [← eq] at running
    cases running

private theorem result_roundtrip (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem result_inj {a b : Source.Result} : a.toExpr = b.toExpr ↔ a = b := by
  constructor
  · intro eq
    exact Option.some.inj (by simpa only [result_roundtrip] using congrArg Expr.toResult eq)
  · rintro rfl
    rfl

private theorem focus_frame {a b : Source.Expr} {f g : Source.Frame}
    (runA : a.toResult = none) (runB : b.toResult = none)
    (eq : f.fill a = g.fill b) : f = g ∧ a = b := by
  cases f <;> cases g <;>
    simp_all [Source.Frame.fill, result_inj, result_roundtrip]
  all_goals grind [result_roundtrip]

private theorem head_operands {e out hole : Source.Expr}
    {s s' : Sparse.State} {frame : Source.Frame} {spawned : List Source.Expr}
    (head : Source.HeadEnvelope e s out s' spawned) (plug : e = frame.fill hole) :
    hole.toResult ≠ none := by
  rcases head with cb | other
  · cases cb <;> cases frame <;> simp_all [Source.Frame.fill]
    all_goals grind [Expr.toResult, result_roundtrip]
  · cases other <;> cases frame <;> simp_all [Source.Frame.fill]
    all_goals grind [Expr.toResult, result_roundtrip]

private theorem snoc_induction {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ front item, motive front → motive (front ++ [item])) :
    motive xs := by
  suffices h : motive xs.reverse.reverse by simpa using h
  generalize xs.reverse = ys
  induction ys with
  | nil => exact nil
  | cons item rest ih => simpa only [List.reverse_cons] using append_singleton rest.reverse item ih

private theorem same_focus {s : Sparse.State}
    {k₁ k₂ : List Source.Frame} {a b a' b' : Source.Expr} {s₁ s₂ : Sparse.State}
    {spawn₁ spawn₂ : List Source.Expr}
    (head₁ : Source.HeadEnvelope a s a' s₁ spawn₁) (head₂ : Source.HeadEnvelope b s b' s₂ spawn₂)
    (eq : Source.fill k₁ a = Source.fill k₂ b) : k₁ = k₂ ∧ a = b := by
  induction k₁ using snoc_induction generalizing k₂ with
  | nil =>
    rcases List.eq_nil_or_concat k₂ with rfl | ⟨inner, frame, rfl⟩
    · exact ⟨rfl, eq⟩
    · simp only [List.concat_eq_append, Source.fill, List.foldl_append] at eq
      have plug : a = frame.fill (Source.fill inner b) := eq
      have step : Source.PrimStep Source.HeadEnvelope (Source.fill inner b) s
          (Source.fill inner b') s₂ spawn₂ := ⟨inner, _, _, rfl, rfl, head₂⟩
      exact (head_operands head₁ plug (Source.prim_step_result_stuck Source.HeadBounds.envelope step)).elim
  | append_singleton inner frame ih =>
    rcases List.eq_nil_or_concat k₂ with rfl | ⟨inner₂, frame₂, rfl⟩
    · simp only [Source.fill, List.foldl_append] at eq
      have plug : b = frame.fill (Source.fill inner a) := eq.symm
      have step : Source.PrimStep Source.HeadEnvelope (Source.fill inner a) s
          (Source.fill inner a') s₁ spawn₁ := ⟨inner, _, _, rfl, rfl, head₁⟩
      exact (head_operands head₂ plug (Source.prim_step_result_stuck Source.HeadBounds.envelope step)).elim
    · simp only [List.concat_eq_append, Source.fill, List.foldl_append] at eq
      have step₁ : Source.PrimStep Source.HeadEnvelope (Source.fill inner a) s
          (Source.fill inner a') s₁ spawn₁ := ⟨inner, _, _, rfl, rfl, head₁⟩
      have step₂ : Source.PrimStep Source.HeadEnvelope (Source.fill inner₂ b) s
          (Source.fill inner₂ b') s₂ spawn₂ := ⟨inner₂, _, _, rfl, rfl, head₂⟩
      obtain ⟨rfl, holes⟩ := focus_frame (Source.prim_step_result_stuck Source.HeadBounds.envelope step₁)
        (Source.prim_step_result_stuck Source.HeadBounds.envelope step₂) eq
      obtain ⟨rfl, rfl⟩ := ih holes
      exact ⟨List.concat_eq_append.symm, rfl⟩


theorem focus_unique {program other : OpenCall.Program} {s : Sparse.State}
    {k l : List Source.Frame} {a b a' b' : Source.Expr} {s₁ s₂ : Sparse.State}
    (first : Head program a s a' s₁ []) (second : Head other b s b' s₂ [])
    (eq : Source.fill k a = Source.fill l b) : k = l ∧ a = b :=
  same_focus (summarize first) (summarize second) eq

theorem no_fork_focus {program : OpenCall.Program} {s next : Sparse.State} {e child : Source.Expr}
    {thread : Thread} {frames : List Source.Frame}
    (step : Step program s e thread next) : e ≠ Source.fill frames (.fork child) := by
  rintro eq
  obtain ⟨_, primitive, _⟩ := step
  obtain ⟨k, redex, reduct, input, _, head⟩ := primitive
  have fork : Source.HeadEnvelope (.fork child) s (.val [.poison]) s [child] := .inr (.fork child)
  have same := (same_focus (summarize head) fork (input.symm.trans eq)).2
  rw [same] at head
  rcases head with entry | (prefixRule | exit) | load
  · cases entry with
    | entry head =>
      cases head with
      | copyBind rule => cases rule
      | openCall rule => cases rule; rename_i pureRule; cases pureRule
  · cases prefixRule with | headImpure rule _ => cases rule
  · cases exit with | headImpure rule _ => cases rule
  · cases load with | copyBind rule => cases rule

private inductive LaterRedex : Source.Expr → Prop where
  | free (p : Sparse.Place) : LaterRedex (.free (.place p))
  | exit (c : CallId) : LaterRedex (.endCall (.val [.callId c]))
  | deref (loc : Location) (tag : Sparse.NumericTag) (size : Nat) :
      LaterRedex (.deref (.val [.pointer loc tag]) size)

private theorem classify {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    (step : Head program e s e' s' []) :
    Entry.Allocation.Head program e s e' s' [] ∨ LaterRedex e := by
  rcases step with step | (step | step) | step
  · exact Or.inl step
  · cases step with
    | letPS result => exact Or.inl (.entry (.copyBind (.bind result)))
    | headImpure exp bor =>
      cases exp with
      | writeBS allocated =>
        cases bor with
        | writeIS lookup access =>
          obtain ⟨old, heap⟩ := Option.isSome_iff_exists.mp allocated
          exact Or.inl (.entry (.openCall (.write rfl heap lookup access)))
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.entry (.copyBind (.bind result)))
    | headImpure exp _ => cases exp; exact Or.inr (.exit _)
  · cases step with
    | copyBind rule => exact Or.inl (.entry (.copyBind rule))
    | derefPS => exact Or.inr (.deref ..)

private theorem not_later {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    (step : Entry.Allocation.Head program e s e' s' []) : ¬ LaterRedex e := by
  intro later
  cases later <;> cases step
  all_goals
    rename_i step
    cases step <;> rename_i rule <;> cases rule
    rename_i pureRule
    cases pureRule

-- A successful non-allocation entry head determines this computation.
private def evaluate (program : OpenCall.Program) (s : Sparse.State) : Source.Expr →
    Option (Source.Expr × Sparse.State)
  | .initCall => some (.val [.callId s.nextCall], Entry.initCall s)
  | .letE x rhs body => rhs.toResult.map (fun r => (body.bindResult x r, s))
  | .copy (.place p) => (s.copy p).map (fun (v, next) => (.val v, next))
  | .retag (.val [.pointer loc old]) (.val [.callId call]) .mutable false 1 .fnEntry =>
    (Entry.retag s loc old call).map (fun next => (.val [.pointer loc s.nextTag], next))
  | .call (.val [.function name]) arg => do
    let r ← arg.toResult
    let fn ← program name
    return (fn.apply r, s)
  | .ref (.place p) => some (.val [.pointer p.location p.tag], s)
  | .caseE (.val [.integer i]) branches =>
    if 0 ≤ i then (branches[i.toNat]?).map (fun out => (out, s)) else none
  | .write (.place p) (.val [val]) => do
    let tree ← s.blocks p.location.1
    let update ← ProtectedWrite.write tree s.calls p
    return (.val [.poison], {OpenCall.overwrite s p.location val with
      blocks := replaceBlock s.blocks p.location.1 update})
  | _ => none

private theorem evaluate_other {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    (step : Entry.Head program e s e' s' []) : evaluate program s e = some (e', s') := by
  cases step with
  | initCallIS => rfl
  | retagIS run => simp [evaluate, run]
  | copyBind rule =>
    cases rule with
    | bind result => simp [evaluate, result]
    | copyPositive size value read =>
      rw [Source.read_mem_locations] at value
      simp [evaluate, Sparse.State.copy, size, value, read]
    | copyZero size value =>
      simp [size, Source.readMem] at value
      subst_vars
      simp [evaluate, Sparse.State.copy, size]
  | openCall rule =>
    cases rule with
    | pure pureRule =>
      cases pureRule with
      | letPS result => simp [evaluate, result]
      | callPS lookup => simp [evaluate, OpenCall.callExpr, lookup, result_roundtrip]
      | refPS => rfl
      | casePS nonnegative found => simp [evaluate, nonnegative, found]
    | write _ _ lookup access => simp [evaluate, lookup, access]

private theorem head_unique {program : OpenCall.Program} {e a b : Source.Expr}
    {s t u : Sparse.State} (first : Entry.Allocation.Head program e s a t [])
    (second : Head program e s b u []) : (a, t) = (b, u) := by
  have other := (classify second).resolve_right (not_later first)
  cases first with
  | alloc fresh _ =>
    cases other with
    | alloc fresh' _ =>
      cases Entry.Allocation.fresh_block_unique fresh fresh'
      rfl
    | entry rule => cases rule <;> rename_i r <;> cases r; contradiction
  | entry rule =>
    cases other with
    | alloc _ _ => cases rule <;> rename_i r <;> cases r; contradiction
    | entry other => exact Option.some.inj ((evaluate_other rule).symm.trans (evaluate_other other))

theorem primitive_unique {program : OpenCall.Program} {e a b : Source.Expr} {s t u : Sparse.State}
    (first : Source.PrimStep (Entry.Allocation.Head program) e s a t [])
    (second : Source.PrimStep (Head program) e s b u []) : (a, t) = (b, u) := by
  obtain ⟨k, redex, out, input, rfl, checked⟩ := first
  obtain ⟨k', redex', out', input', rfl, any⟩ := second
  obtain ⟨rfl, rfl⟩ := same_focus (summarize (Or.inl checked)) (summarize any) (input.symm.trans input')
  have eq := head_unique checked any
  cases eq
  rfl

private theorem running {program : OpenCall.Program} {e last : Source.Expr} {s final : Sparse.State}
    {n : Nat} (run : Source.Steps (Entry.Allocation.Head program) (n + 1) e s last final) :
    e.toResult = none := by
  obtain ⟨e', next, ⟨k, redex, out, inp, eq, head⟩, _⟩ := run
  exact Source.prim_step_result_stuck (bounds program)
    ⟨k, redex, out, inp, eq, Or.inl head⟩

theorem of_steps {program : OpenCall.Program} {e last : Source.Expr} {s final : Sparse.State} {n : Nat}
    (run : Source.Steps (Entry.Allocation.Head program) n e s last final) (live : last.toResult = none) :
    Prefix program n (.inl e, s) (.inl last, final) := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .done
  | succ n ih =>
    obtain ⟨e', next, checked, rest⟩ := run
    have nextRunning : e'.toResult = none := by
      cases n with
      | zero => exact rest.1 ▸ live
      | succ n => exact running rest
    have nextEq : asThread e' = .inl e' := by simp [asThread, nextRunning]
    obtain ⟨k, redex, out, input, output, head⟩ := checked
    refine .advance ⟨e', ⟨k, redex, out, input, output, Or.inl head⟩, nextEq.symm⟩ ?_ (ih rest)
    rintro thread state ⟨a, any, rfl⟩
    have agree := primitive_unique ⟨k, redex, out, input, output, head⟩ any
    cases agree
    exact congrArg (fun thread => (thread, next)) nextEq


private def ActivationHead (program : OpenCall.Program) : Source.HeadRelation :=
  fun e s out next spawned =>
    OpenCall.Head program e s out next spawned ∨
    SuffixHead e s out next spawned ∨ LoadHead e s out next spawned

private theorem activation_prim {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} :
    Activation.Step program s e thread next ↔
      ∃ out, Source.PrimStep (ActivationHead program) e s out next [] ∧ thread = asThread out := by
  constructor
  · rintro (⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩ |
      (⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩ | ⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩))
    · exact ⟨out, ⟨k, a, b, input, output, Or.inl h⟩, rfl⟩
    · exact ⟨out, ⟨k, a, b, input, output, Or.inr (Or.inl h)⟩, rfl⟩
    · exact ⟨out, ⟨k, a, b, input, output, Or.inr (Or.inr h)⟩, rfl⟩
  · rintro ⟨out, ⟨k, a, b, input, output, h | (h | h)⟩, rfl⟩
    · exact Or.inl ⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨out, ⟨k, a, b, input, output, h⟩, rfl⟩)

private theorem inject_head {program : OpenCall.Program} {e out : Source.Expr} {s next : Sparse.State}
    (head : ActivationHead program e s out next []) : Head program e s out next [] :=
  head.elim (fun h => Or.inl (.entry (.openCall h))) Or.inr

theorem of_activation {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} (step : Activation.Step program s e thread next) : Step program s e thread next := by
  obtain ⟨out, ⟨k, a, b, input, output, rule⟩, rfl⟩ := activation_prim.mp step
  exact ⟨out, ⟨k, a, b, input, output, inject_head rule⟩, rfl⟩

private theorem head_coverage {program : OpenCall.Program} {e out : Source.Expr} {s next : Sparse.State}
    (head : Head program e s out next []) : ActivationHead program e s out next [] ∨ EntryEvent e := by
  rcases head with h | h
  · cases h with
    | alloc => exact Or.inr .alloc
    | entry h =>
      cases h with
      | initCallIS => exact Or.inr .initCall
      | retagIS => exact Or.inr (.retag ..)
      | openCall h => exact Or.inl (Or.inl h)
      | copyBind h => exact Or.inl (Or.inr (Or.inr (.copyBind h)))
  · exact Or.inl (Or.inr h)

private theorem no_entry_effect {program : OpenCall.Program} {e out : Source.Expr} {s next : Sparse.State}
    (rule : ActivationHead program e s out next []) : ¬ EntryEvent e := by
  intro effect
  have summary := summarize (inject_head rule)
  rcases summary with cb | remaining
  · cases effect <;> cases cb
  · cases effect <;> cases remaining
    all_goals
      rcases rule with h | (h | h) | h
      · cases h with | pure r => cases r
      · cases h with | headImpure r _ => cases r
      · cases h with | headImpure r _ => cases r
      · cases h with | copyBind r => cases r

theorem step_coverage {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} (step : Step program s e thread next) :
    Activation.Step program s e thread next ∨
      ((∃ frames redex, e = Source.fill frames redex ∧ EntryEvent redex) ∧
        ¬ Concurrent.Reducible (Activation.Step program) s e) := by
  obtain ⟨out, ⟨k, a, b, input, output, rule⟩, rfl⟩ := step
  rcases head_coverage rule with covered | new
  · exact Or.inl (activation_prim.mpr ⟨out, ⟨k, a, b, input, output, covered⟩, rfl⟩)
  · refine Or.inr ⟨⟨k, a, input, new⟩, ?_⟩
    rintro ⟨_, _, other⟩
    obtain ⟨_, ⟨_, _, _, input', _, otherRule⟩, _⟩ := activation_prim.mp other
    obtain ⟨_, rfl⟩ := same_focus (summarize rule) (summarize (inject_head otherRule)) (input.symm.trans input')
    exact no_entry_effect otherRule new

theorem activation_of_step {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} (ready : Concurrent.Reducible (Activation.Step program) s e)
    (step : Step program s e thread next) : Activation.Step program s e thread next :=
  (step_coverage step).resolve_right (fun added => added.2 ready)

/-- Opening an explicit fresh scope is a combined-runtime transition, but
the current post-entry caller cannot take an InitCall head under a let. -/
theorem init_call_focus {program : OpenCall.Program} (s : Sparse.State) (frames : List Source.Frame) :
    Step program s (Source.fill frames .initCall)
      (asThread (Source.fill frames (.val [.callId s.nextCall]))) (Entry.initCall s) ∧
    ¬ Concurrent.Reducible (Activation.Step program) s (Source.fill frames .initCall) := by
  have entry : Head program .initCall s (.val [.callId s.nextCall]) (Entry.initCall s) [] :=
    .inl (.entry (.initCallIS s))
  refine ⟨⟨_, ⟨frames, _, _, rfl, rfl, entry⟩, rfl⟩, ?_⟩
  rintro ⟨_, _, actual⟩
  obtain ⟨_, ⟨_, _, _, input, _, rule⟩, _⟩ := activation_prim.mp actual
  obtain ⟨_, rfl⟩ := same_focus (summarize entry) (summarize (inject_head rule)) input
  exact no_entry_effect rule .initCall

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
