module
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Defs
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Thms

namespace Silmaril.Formats.Lemon.Runtime.SourceLoop.Proofs

variable {C A K S R T V W O : Type}

private theorem sequence_sound (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) {tokens : List (TokenCall S T A)}
    {parser : Parser C A K S V} {world : W} {report : CompleteReport C A K S R V W O}
    (source : Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report) :
    runComplete machine hooks capacity fuel eof eofExtra tokens parser world = report ∧
      ∀ call ∈ report.calls, call.halt.returned := by
  induction source with
  | eof call =>
    obtain ⟨actual, returned⟩ := (runPush_iff machine hooks capacity fuel _ _ _ _ _).mp call
    simp [runComplete, actual, CompleteReport.eof, returned]
  | stop call stop =>
    obtain ⟨actual, returned⟩ := (runPush_iff machine hooks capacity fuel _ _ _ _ _).mp call
    simp [runComplete, actual, stop, CompleteReport.stop, returned]
  | shift call shifted _ ih =>
    have actual := ((runPush_iff machine hooks capacity fuel _ _ _ _ _).mp call).1
    simp [runComplete, actual, shifted, CompleteReport.shift, ih.1, Halt.returned]
    exact ih.2

private theorem sequence_complete (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let report := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    (∀ call ∈ report.calls, call.halt.returned) →
      Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report := by
  dsimp only
  induction tokens generalizing parser world with
  | nil =>
    rw [runComplete]
    intro returned
    exact .eof ((runPush_iff machine hooks capacity fuel _ _ _ _ _).mpr
      ⟨rfl, returned _ (by simp [CompleteReport.eof])⟩)
  | cons token tokens ih =>
    rw [runComplete]
    dsimp only
    split
    · rename_i shifted
      intro returned
      refine .shift ((runPush_iff machine hooks capacity fuel _ _ _ _ _).mpr
        ⟨rfl, returned _ (by simp [CompleteReport.shift])⟩) shifted (ih _ _ ?_)
      intro call member
      exact returned call (List.mem_cons_of_mem _ member)
    · rename_i stopped
      intro returned
      exact .stop ((runPush_iff machine hooks capacity fuel _ _ _ _ _).mpr
        ⟨rfl, returned _ (by simp [CompleteReport.stop])⟩) stopped

public theorem sequence_iff (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) (report : CompleteReport C A K S R V W O) :
    Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report ↔
      runComplete machine hooks capacity fuel eof eofExtra tokens parser world = report ∧
        ∀ call ∈ report.calls, call.halt.returned := by
  refine ⟨sequence_sound machine hooks capacity fuel eof eofExtra, ?_⟩
  rintro ⟨rfl, returned⟩
  exact sequence_complete machine hooks capacity fuel eof eofExtra tokens parser world returned

public theorem calls_eq_prefix (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let result := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    result.calls = runPushes machine hooks capacity
      ((completeRequests fuel eof eofExtra tokens).take result.calls.length) parser world := by
  dsimp only
  induction tokens generalizing parser world with
  | nil => rfl
  | cons token tokens ih =>
    rw [runComplete]
    dsimp only
    split
    · simp [CompleteReport.shift, completeRequests, runPushes, ← ih]
    · rfl

public theorem summary_events (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let result := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    result.summary.events = result.calls.flatMap (·.events) := by
  dsimp only
  induction tokens generalizing parser world with
  | nil => simp [runComplete, CompleteReport.eof]
  | cons token tokens ih =>
    rw [runComplete]
    dsimp only
    split
    · simp [CompleteReport.shift, ih]
    · simp [CompleteReport.stop]
      split <;> simp

public theorem accepted_calls (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let result := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    result.summary.halt = .accepted →
      result.calls = runPushes machine hooks capacity
        (completeRequests fuel eof eofExtra tokens) parser world ∧
      result.calls.getLast?.map (·.halt) = some .accepted ∧
      (∀ call ∈ result.calls, call.halt.returned) := by
  dsimp only
  induction tokens generalizing parser world with
  | nil =>
    intro accepted
    change (runPush machine hooks capacity fuel (.eof eof) eofExtra parser world).halt = .accepted at accepted
    simp [runComplete, CompleteReport.eof, runPushes, completeRequests, accepted, Halt.returned]
  | cons token tokens ih =>
    rw [runComplete]
    dsimp only
    split
    · rename_i shifted
      intro accepted
      obtain ⟨callsEq, ends, returned⟩ := ih _ _ accepted
      refine ⟨?_, ?_, ?_⟩
      · simp only [CompleteReport.shift, completeRequests, runPushes, callsEq]
      · have nonempty : (runComplete machine hooks capacity fuel eof eofExtra tokens
            (runPush machine hooks capacity fuel token.input token.extra parser world).state
            (runPush machine hooks capacity fuel token.input token.extra parser world).world).calls ≠ [] := by
          intro empty
          simp [empty] at ends
        simp only [CompleteReport.shift, List.getLast?_cons_of_ne_nil nonempty, ends]
      · simp only [CompleteReport.shift, List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp [shifted, Halt.returned], returned⟩
    · simp only [CompleteReport.stop]
      split <;> simp_all

private theorem accepts_of_last {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}
    {capacity fuel : Nat} {eof : T} {eofExtra : A} {tokens : List (TokenCall S T A)}
    {parser : Parser C A K S V} {world : W} {report : CompleteReport C A K S R V W O}
    (source : Sequence machine handler capacity fuel eof eofExtra tokens parser world report)
    (full : report.calls.length = tokens.length + 1)
    (last : report.calls.getLast?.map (·.halt) = some .accepted) :
    report.summary.halt = .accepted := by
  induction source with
  | eof _ => simpa [CompleteReport.eof] using last
  | stop _ _ =>
    simp only [CompleteReport.stop, List.length_cons, List.length_nil] at full
    omega
  | @shift token tokens parser world head tail _ _ _ ih =>
    simp only [CompleteReport.shift, List.length_cons] at full
    have tailFull : tail.calls.length = tokens.length + 1 := by omega
    have nonempty : tail.calls ≠ [] := by
      intro empty
      simp [empty] at tailFull
    exact ih tailFull (by simpa only [CompleteReport.shift, List.getLast?_cons_of_ne_nil nonempty] using last)

public theorem accepted_replay (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) {tokens : List (TokenCall S T A)}
    {parser : Parser C A K S V} {world : W} {report : CompleteReport C A K S R V W O}
    (source : Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report)
    (full : report.calls.length = tokens.length + 1)
    (last : report.calls.getLast?.map (·.halt) = some .accepted) :
    let replay := runPushes machine hooks capacity (completeRequests fuel eof eofExtra tokens) parser world
    report.summary.halt = .accepted ∧ report.calls = replay ∧
      report.summary.events = replay.flatMap (·.events) := by
  have actual := (sequence_sound machine hooks capacity fuel eof eofExtra source).1
  have accepted := accepts_of_last source full last
  have allCalls := accepted_calls machine hooks capacity fuel eof eofExtra tokens parser world
  have allEvents := summary_events machine hooks capacity fuel eof eofExtra tokens parser world
  dsimp only at allCalls allEvents
  rw [actual] at allCalls allEvents
  have calls := (allCalls accepted).1
  exact ⟨accepted, calls, allEvents.trans (congrArg (List.flatMap (·.events)) calls)⟩

end Silmaril.Formats.Lemon.Runtime.SourceLoop.Proofs
