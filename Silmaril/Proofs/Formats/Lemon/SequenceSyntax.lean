module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Defs
import Silmaril.Formats.Lemon.Runtime.Execution.Thms

namespace Silmaril.Proofs.Formats.Lemon.SequenceSyntax

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Table (Key)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushTable)
open Silmaril.Formats.Lemon.Runtime

private theorem feed_fits {C A K S R T V W O : Type}
    {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}
    {capacity : Nat} {context : C} {extra : A} {input : Input S T}
    {stack result : List (Entry K S V)} {before after : W} {events : List (Event S R O)}
    (feed : Feed machine handler capacity context extra input stack before result after events) :
    stack.length + 1 ≤ capacity → result.length + 1 ≤ capacity := by
  induction feed with
  | shift _ room _ => exact fun _ => Nat.succ_le_of_lt room
  | reduce _ _ room _ _ ih => exact fun _ => ih (Nat.succ_le_of_lt room)
  | accept _ _ =>
    simp only [List.length_nil, List.length_cons, Nat.zero_add]
    omega
  | error _ _ _ => exact id
  | overflow full _ _ _ =>
    simp only [List.length_nil, Nat.zero_add]
    omega

private theorem push_projection {T : Type} (table : PushTable) (capacity fuel : Nat) (look : Look T)
    (parser : Parser Unit Unit PushControl Key (Tree T)) (fit : parser.stack.length + 1 ≤ capacity) :
    SyntaxReport.ofPush
      (runPush (table.machine Tree.leaf) (syntaxHooks table) capacity fuel look.input () parser ()) =
      push table capacity fuel look parser.stack := by
  have context : parser.context = () := Subsingleton.elim _ _
  simp only [runPush, ite_eq_left fit, context, SyntaxReport.ofPush, push, pushWith,
    PushTable.machine, syntaxHooks]

public theorem runCompleteSyntax_eq_run {T : Type} (table : PushTable) (capacity fuel : Nat)
    (eof : T) (tokens : List (Token T)) (parser : Parser Unit Unit PushControl Key (Tree T))
    (fit : parser.stack.length + 1 ≤ capacity) :
    SyntaxReport.ofPush (runCompleteSyntax table capacity fuel eof tokens parser).summary =
      run table capacity fuel eof tokens parser.stack := by
  induction tokens generalizing parser with
  | nil => exact push_projection table capacity fuel (.eof eof) parser fit
  | cons token tokens ih =>
    let machine := table.machine (Tree.leaf (T := T))
    let hooks := syntaxHooks (T := T) table
    let head := runPush machine hooks capacity fuel (.token (Key.terminal (.token token.name)) token)
      () parser ()
    have projection : SyntaxReport.ofPush head =
        pushWith table.queries capacity fuel (.token token) parser.stack :=
      push_projection table capacity fuel (.token token) parser fit
    rw [run, runWith, ← projection]
    change SyntaxReport.ofPush
      (if head.halt = .shifted then
        CompleteReport.shift head (runComplete machine hooks capacity fuel ⟨"", eof⟩ ()
          (tokens.map Token.call) head.state head.world)
       else CompleteReport.stop head).summary = _
    by_cases shifted : head.halt = .shifted
    · have returned : head.halt.returned := by simp [shifted, Halt.returned]
      have trace := runPush_sound machine hooks capacity fuel _ () parser () fit returned
      have nextFits := feed_fits trace.2.2 fit
      have world : head.world = () := Subsingleton.elim _ _
      rw [ite_eq_left shifted, world]
      have shiftedSyntax : (SyntaxReport.ofPush head).halt = .shifted := shifted
      simp only [ite_eq_left shiftedSyntax]
      change { SyntaxReport.ofPush (runCompleteSyntax table capacity fuel eof tokens head.state).summary
          with events := head.events ++
            (runCompleteSyntax table capacity fuel eof tokens head.state).summary.events } =
        { run table capacity fuel eof tokens head.state.stack with
          events := head.events ++ (run table capacity fuel eof tokens head.state.stack).events }
      rw [← ih head.state nextFits]
      rfl
    · simp only [ite_eq_right shifted, CompleteReport.stop]
      by_cases accepted : head.halt = .accepted <;> simp [SyntaxReport.ofPush, shifted, accepted]

end Silmaril.Proofs.Formats.Lemon.SequenceSyntax
