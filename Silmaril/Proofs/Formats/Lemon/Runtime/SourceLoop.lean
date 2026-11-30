module
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Defs

namespace Silmaril.Formats.Lemon.Runtime.SourceLoop.Proofs

variable {C A K S R T V W O : Type}

private theorem cleanup_sound (hooks : Hooks C A K S R T V W O) (context : C) (extra : Option A)
    (stack : List (Entry K S V)) (before : W) :
    let (after, events) := hooks.cleanup context extra stack before
    Cleanup hooks.handler context extra stack before after events := by
  induction stack generalizing before with
  | nil => exact .nil before
  | cons entry stack ih =>
    cases h : hooks.discard context extra entry before with
    | mk middle effects =>
      simp only [Hooks.cleanup, h]
      exact .cons h (ih middle)

private theorem cleanup_eq (hooks : Hooks C A K S R T V W O) {context : C} {extra : Option A}
    {stack : List (Entry K S V)} {before after : W} {events : List (Event S R O)}
    (trace : Cleanup hooks.handler context extra stack before after events) :
    hooks.cleanup context extra stack before = (after, events) := by
  induction trace with
  | nil => rfl
  | cons discard _ ih =>
    change hooks.discard _ _ _ _ = _ at discard
    simp only [Hooks.cleanup, discard, ih]

private theorem overflow_eq (hooks : Hooks C A K S R T V W O) {context : C} {extra : A}
    {stack : List (Entry K S V)} {before middle after : W} {events : List (Event S R O)}
    {effects : List O} (pop : Cleanup hooks.handler context (some extra) stack before middle events)
    (overflow : hooks.handler.overflow context extra middle after effects) :
    hooks.onOverflow context extra stack before =
      ⟨.overflow, [], after, events ++ [.overflow] ++ effects.map Event.effect⟩ := by
  change hooks.overflow _ _ _ = _ at overflow
  simp only [Hooks.onOverflow, cleanup_eq hooks pop, overflow]

/-- Interpret the residual part after a single source step. -/
private def resume (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) (fuel : Nat)
    (events : List (Event S R O)) : Next K S V W → Report (List (Entry K S V)) W S R O
  | .stop halt stack world => ⟨halt, stack, world, events⟩
  | .again cursor =>
    let tail := runFeed machine hooks capacity context extra input fuel cursor.stack cursor.world
    { tail with events := events ++ tail.events }

private theorem base_room {α : Type} {rhs base : List α} {capacity : Nat}
    (fit : (rhs ++ base).length + 1 ≤ capacity)
    (emptyCheck : rhs ≠ [] ∨ base.length + 1 < capacity) :
    base.length + 1 < capacity := by
  rcases emptyCheck with nonempty | room
  · have positive : 0 < rhs.length := List.length_pos_iff.mpr nonempty
    simp only [List.length_append] at fit
    omega
  · exact room

private theorem step_eq (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) (fuel : Nat)
    {cursor : Cursor K S V W} {next : Next K S V W} {events : List (Event S R O)}
    (step : Step machine hooks.handler capacity context extra input cursor next events)
    (aligned : cursor.action = machine.top cursor.stack) (fit : cursor.stack.length + 1 ≤ capacity) :
    runFeed machine hooks capacity context extra input (fuel + 1) cursor.stack cursor.world =
      resume machine hooks capacity context extra input fuel events next := by
  cases step with
  | @reduce action target rule rhs base before after value effects select room body goto valid =>
    change action = machine.top (rhs ++ base) at aligned
    rw [aligned] at select
    change hooks.reduce context extra rule rhs input before = (value, after, effects) at body
    simp [runFeed, select, Nat.ne_of_lt (base_room fit room), goto, valid, body, resume]
  | shift select token valid room =>
    dsimp only at aligned ⊢
    subst input
    rw [aligned] at select
    simp [runFeed, select, valid, Nat.ne_of_lt room, resume]
  | shiftOverflow select token valid full pop over =>
    dsimp only at aligned ⊢
    subst input
    rw [aligned] at select
    simpa [runFeed, select, valid, full, resume] using overflow_eq hooks pop over
  | emptyOverflow select full pop over =>
    dsimp only at aligned ⊢
    rw [aligned] at select
    simpa [runFeed, select, full, resume] using overflow_eq hooks pop over
  | accept select accept =>
    dsimp only at aligned ⊢
    rw [aligned] at select
    change hooks.accept _ _ _ = _ at accept
    simp [runFeed, select, accept, resume]
  | error select syntaxError destroy =>
    dsimp only at aligned ⊢
    rw [aligned] at select
    change hooks.syntaxError _ _ _ _ = _ at syntaxError
    change hooks.discardInput _ _ _ _ = _ at destroy
    simp [runFeed, select, syntaxError, destroy, resume]

private theorem again_inv (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    {cursor next : Cursor K S V W} {events : List (Event S R O)}
    (step : Step machine handler capacity context extra input cursor (.again next) events)
    (fit : cursor.stack.length + 1 ≤ capacity) :
    next.action = machine.top next.stack ∧ next.stack.length + 1 ≤ capacity := by
  cases step with
  | reduce _ room _ _ _ => exact ⟨rfl, Nat.succ_le_of_lt (base_room fit room)⟩

private theorem halt_returned (machine : Machine K S R T V)
    (handler : Handler C A K S R T V W O) (capacity : Nat)
    (context : C) (extra : A) (input : Input S T) {count : Nat}
    {cursor : Cursor K S V W} {report : Report (List (Entry K S V)) W S R O}
    (trace : Returns machine handler capacity context extra input count cursor report) :
    report.halt.returned := by
  induction trace with
  | stop step => cases step <;> trivial
  | again _ _ ih => exact ih

public theorem returns_runFeed (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    {count : Nat} {cursor : Cursor K S V W} {report : Report (List (Entry K S V)) W S R O}
    (trace : Returns machine hooks.handler capacity context extra input count cursor report)
    (fuel : Nat) (budget : count ≤ fuel)
    (aligned : cursor.action = machine.top cursor.stack) (fit : cursor.stack.length + 1 ≤ capacity) :
    runFeed machine hooks capacity context extra input fuel cursor.stack cursor.world = report := by
  induction trace generalizing fuel with
  | stop step =>
    cases fuel with
    | zero => omega
    | succ fuel => exact step_eq machine hooks capacity context extra input fuel step aligned fit
  | again step rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ⟨nextAligned, nextFit⟩ := again_inv machine hooks.handler capacity context extra input step fit
      rw [step_eq machine hooks capacity context extra input fuel step aligned fit]
      simp only [resume, ih fuel (by omega) nextAligned nextFit]

private theorem runFeed_returns (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    (fuel : Nat) (stack : List (Entry K S V)) (world : W) :
    stack.length + 1 ≤ capacity →
    let report := runFeed machine hooks capacity context extra input fuel stack world
    report.halt.returned →
    ∃ count ≤ fuel, Returns machine hooks.handler capacity context extra input count
      ⟨machine.top stack, stack, world⟩ report := by
  dsimp only
  fun_induction runFeed machine hooks capacity context extra input fuel stack world with
  | case1 => intro _ outside; exact False.elim outside
  | case2 => intro _ outside; exact False.elim outside
  | case3 => intro _ outside; exact False.elim outside
  | case4 => intro _ outside; exact False.elim outside
  | case5 fuel stack world target select major minor token valid full =>
    intro _ _
    cases h : hooks.cleanup context (some extra) stack world with
    | mk middle events =>
      cases h' : hooks.overflow context extra middle with
      | mk after effects =>
        have pop := cleanup_sound hooks context (some extra) stack world
        rw [h] at pop
        refine ⟨1, by omega, ?_⟩
        simp only [Hooks.onOverflow, h, h']
        exact .stop (.shiftOverflow select token (by simpa using valid) full pop h')
  | case6 fuel stack _ _ select _ _ token valid notFull =>
    intro fit _
    exact ⟨1, by omega, .stop (.shift select token (by simpa using valid) (by omega))⟩
  | case7 => intro _ outside; exact False.elim outside
  | case8 fuel stack world rule arity select enough rest full =>
    intro fit _
    have dropFull : (stack.drop arity).length + 1 = capacity := full
    have empty : arity = 0 := by
      simp only [List.length_drop] at dropFull
      omega
    subst arity
    cases h : hooks.cleanup context (some extra) stack world with
    | mk middle events =>
      cases h' : hooks.overflow context extra middle with
      | mk after effects =>
        have pop := cleanup_sound hooks context (some extra) stack world
        rw [h] at pop
        refine ⟨1, by omega, ?_⟩
        simp only [Hooks.onOverflow, h, h']
        exact .stop (.emptyOverflow select (by simpa using dropFull) pop h')
  | case9 => intro _ outside; exact False.elim outside
  | case10 fuel stack world rule arity select enough rest notFull target valid value middle effects body report ih =>
    intro fit returned
    have restRoom : rest.length + 1 < capacity := by
      have notFull' : (stack.drop arity).length + 1 ≠ capacity := notFull
      change (stack.drop arity).length + 1 < capacity
      simp only [List.length_drop] at notFull' ⊢
      omega
    have length : (stack.take arity).length = arity := by simp [Nat.min_eq_left (Nat.le_of_not_gt enough)]
    have split : stack.take arity ++ rest = stack := List.take_append_drop _ _
    obtain ⟨count, bounded, tail⟩ := ih (Nat.succ_le_of_lt restRoom) returned
    refine ⟨count + 1, by omega, .again ?_ tail⟩
    rw [← split] at ⊢
    exact .reduce (by simpa only [split, length] using select) (.inr restRoom) body rfl
      (by simpa [Machine.top] using valid)
  | case11 fuel _ _ _ _ onAccept select =>
    intro _ _
    exact ⟨1, by omega, .stop (.accept select onAccept)⟩
  | case12 => intro _ outside; exact False.elim outside
  | case13 fuel _ _ select _ _ onError _ _ onDiscard =>
    intro _ _
    exact ⟨1, by omega, .stop (.error select onError onDiscard)⟩

public theorem runPush_iff (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V)
    (world : W) (report : Report (Parser C A K S V) W S R O) :
    (∃ count ≤ fuel, Push machine hooks.handler capacity input extra parser world count report) ↔
      runPush machine hooks capacity fuel input extra parser world = report ∧ report.halt.returned := by
  constructor
  · rintro ⟨count, budget, fit, feed, trace, rfl⟩
    have run := returns_runFeed machine hooks capacity parser.context extra input trace fuel budget rfl fit
    exact ⟨by simp only [runPush, ite_eq_left fit, run],
      halt_returned machine hooks.handler capacity parser.context extra input trace⟩
  · rintro ⟨execution, returned⟩
    rw [← execution] at returned ⊢
    by_cases fit : parser.stack.length + 1 ≤ capacity
    · simp only [runPush, ite_eq_left fit] at returned ⊢
      obtain ⟨count, budget, trace⟩ :=
        runFeed_returns machine hooks capacity parser.context extra input fuel parser.stack world fit returned
      exact ⟨count, budget, fit, _, trace, rfl⟩
    · simp only [runPush, ite_eq_right fit] at returned
      exact False.elim returned

end Silmaril.Formats.Lemon.Runtime.SourceLoop.Proofs
