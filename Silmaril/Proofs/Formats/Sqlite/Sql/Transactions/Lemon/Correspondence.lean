module
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Correspondence.Defs

namespace Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon

open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon
open Silmaril.Formats.Lemon.Table.Runtime (PushQueries)
open Silmaril.Formats.Lemon.Runtime (Hooks Input Machine Entry runFeed)

private theorem runFeed_add_of_completed
    {C A K S R T V W O : Type} (machine : Machine K S R T V)
    (hooks : Hooks C A K S R T V W O) (cap : Nat) (context : C) (extra : A) (input : Input S T)
    (fuel more : Nat) (stack : List (Entry K S V)) (world : W)
    (completed : (runFeed machine hooks cap context extra input fuel stack world).halt ≠
      .exhausted) :
    runFeed machine hooks cap context extra input (fuel + more) stack world =
      runFeed machine hooks cap context extra input fuel stack world := by
  induction fuel generalizing stack world with
  | zero => exact (completed rfl).elim
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases action : machine.decide (machine.top stack) input <;>
      simp only [runFeed, action] at completed ⊢
    case reduce =>
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      rw [ih]
      simp_all

private theorem token_mem (token : Token) : token ∈ Token.alphabet := by
  cases token <;> decide

private theorem localCheck {table : PushQueries} {frontier : List Certificate.Node}
    (checked : Certificate.check table frontier = true)
    {node : Certificate.Node} (member : node ∈ frontier) (input : Option Token) :
    Certificate.checkStep table frontier node input = true := by
  have all := (Bool.and_eq_true_iff.mp checked).2
  have inputs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all node member)).2
  apply List.all_eq_true.mp inputs
  cases input with
  | none => simp
  | some token => simp [token_mem token]

private theorem feed_more_eq {table : PushQueries} {stack : Stack} {input : Option Token}
    (more : Nat) (completed : (feed table fuelBound stack input).halt ≠ .exhausted) :
    feed table (fuelBound + more) stack input = feed table fuelBound stack input :=
  runFeed_add_of_completed _ _ _ _ _ _ _ more _ _ completed

private theorem runFrom_eq {table : PushQueries} {frontier : List Certificate.Node}
    (checked : Certificate.check table frontier = true) (more : Nat)
    (tokens : List Token) (node : Certificate.Node) (member : node ∈ frontier) :
    runFrom table (fuelBound + more) node.stack tokens =
      syntaxResult (recognizeFrom node.phase tokens) := by
  induction tokens generalizing node with
  | nil =>
    have cell := localCheck checked member none
    cases h : finish node.phase with
    | none =>
      have halt : (feed table fuelBound node.stack none).halt = .rejected := by
        simpa [Certificate.checkStep, h] using cell
      rw [runFrom, feed_more_eq more (by simp [halt])]
      simp [recognizeFrom, h, halt, syntaxResult]
    | some out =>
      have result : (feed table fuelBound node.stack none).halt = .accepted ∧
          observations (feed table fuelBound node.stack none) = out := by
        simpa [Certificate.checkStep, h] using cell
      rw [runFrom, feed_more_eq more (by simp [result.1])]
      simp [recognizeFrom, h, result.1, result.2, syntaxResult]
  | cons token tail ih =>
    have cell := localCheck checked member (some token)
    cases h : advance node.phase token with
    | none =>
      have halt : (feed table fuelBound node.stack (some token)).halt = .rejected := by
        simpa [Certificate.checkStep, h] using cell
      rw [runFrom, feed_more_eq more (by simp [halt])]
      simp [recognizeFrom, h, halt, syntaxResult]
    | some step =>
      obtain ⟨next, out⟩ := step
      let report := feed table fuelBound node.stack (some token)
      have result : report.halt = .shifted ∧ observations report = out ∧
          (⟨next, report.state⟩ : Certificate.Node) ∈ frontier := by
        simpa [Certificate.checkStep, h, report] using cell
      rw [runFrom, feed_more_eq more (by simp [show (feed table fuelBound node.stack (some token)).halt = .shifted from result.1])]
      change (if report.halt = .shifted then
          (runFrom table (fuelBound + more) report.state tail).map (observations report ++ ·)
        else .error report.halt) = _
      rw [ite_eq_left result.1, result.2.1, ih ⟨next, report.state⟩ result.2.2]
      cases htail : recognizeFrom next tail <;>
        simp [recognizeFrom, h, htail, syntaxResult, Except.map]

public theorem run_eq {table : PushQueries} {frontier : List Certificate.Node}
    (checked : Certificate.check table frontier = true) (more : Nat) (tokens : List Token) :
    run table (fuelBound + more) tokens = syntaxResult (recognize tokens) :=
  runFrom_eq checked more tokens Certificate.initial (of_decide_eq_true
    (Bool.and_eq_true_iff.mp checked).1)

public theorem check_of_sameFeeds {reference candidate : PushQueries}
    {frontier : List Certificate.Node}
    (checked : Certificate.check reference frontier = true)
    (same : Certificate.sameFeeds reference candidate frontier = true) :
    Certificate.check candidate frontier = true := by
  simp only [Certificate.check, Certificate.checkNode, Bool.and_eq_true_iff, List.all_eq_true] at checked ⊢
  refine ⟨checked.1, fun node mem => ⟨(checked.2 node mem).1, ?_⟩⟩
  intro input inputMem
  have reports := List.all_eq_true.mp (List.all_eq_true.mp same node mem) input inputMem
  have equal := of_decide_eq_true reports
  simpa only [Certificate.checkStep, ← equal] using (checked.2 node mem).2 input inputMem

end Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon
