module

public import Silmaril.Numeric.TimeZone.Database.Defs

public section

namespace Silmaril.Proofs.Numeric.TimeZone.Database

open Silmaril.Numeric.TimeZone Silmaril.Numeric.TimeZone.Database

private theorem matchesTrace_cons (db : Database) (read : Read) (trace : List Read) :
    db.MatchesTrace (read :: trace) ↔ db.entry read.key = read.entry ∧ db.MatchesTrace trace :=
  List.forall_mem_cons

private theorem resolveFrom_matchesTrace (db : Database) (key : String) (seen : List String)
    (remaining : Nat) : db.MatchesTrace (Internal.resolveFrom db key seen remaining).trace := by
  induction remaining generalizing key seen <;>
    rw [Internal.resolveFrom, matchesTrace_cons] <;>
    refine ⟨rfl, ?_⟩
  · split <;> (try split) <;> simp [MatchesTrace]
  · rename_i remaining ih
    split <;> (try split) <;> first | exact ih _ _ | simp [MatchesTrace]

private theorem resolveFrom_eq_of_matchesTrace {db other : Database} {key : String}
    {seen : List String} {remaining : Nat}
    (agreement : other.MatchesTrace (Internal.resolveFrom db key seen remaining).trace) :
    Internal.resolveFrom other key seen remaining = Internal.resolveFrom db key seen remaining := by
  induction remaining generalizing key seen <;>
    rw [Internal.resolveFrom.eq_def db] at agreement ⊢ <;>
    rw [matchesTrace_cons] at agreement <;>
    rw [Internal.resolveFrom.eq_def other, agreement.1]
  rename_i remaining ih
  cases entryEq : db.entry key with
  | none => rfl
  | some entry =>
    cases entry with
    | zone zone => rfl
    | «alias» target =>
      by_cases cycle : target ∈ key :: seen
      · simp [cycle]
      · simp only [entryEq, ite_eq_right cycle] at agreement
        simp only [ite_eq_right cycle, ih agreement.2]

theorem query_matchesTrace {α : Type} (db : Database) (request : Query α) :
    db.MatchesTrace (db.query request).trace :=
  resolveFrom_matchesTrace db request.key [] request.maxHops

theorem query_eq_of_matchesTrace {α : Type} {db other : Database} {request : Query α}
    (agreement : other.MatchesTrace (db.query request).trace) :
    other.query request = db.query request := by
  unfold query
  rw [resolveFrom_eq_of_matchesTrace agreement]

theorem query_eq_of_includedIn {α : Type} {db other : Database} {request : Query α}
    (included : db.IncludedIn other)
    (present : ∀ read ∈ (db.query request).trace, read.entry.isSome = true) :
    other.query request = db.query request := by
  apply query_eq_of_matchesTrace
  intro read member
  have observed := query_matchesTrace db request read member
  have existsEntry := present read member
  cases entryEq : read.entry with
  | none => simp [entryEq] at existsEntry
  | some entry => exact included (observed.trans entryEq)

end Silmaril.Proofs.Numeric.TimeZone.Database
