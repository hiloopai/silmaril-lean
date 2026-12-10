module

public import Silmaril.Calculi.Forsp.Spec

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {rel : PrimSpec S D P W}
variable {c c' : ListConfig S D P W} {r : ListResult S D P W} {n m : Nat}

theorem stepSave (h : Step rules rel c r) (frames : List (Obj S D P × Env S D P)) :
    Step rules rel (c.save frames) (r.save frames) := by
  cases h with
  | done =>
    cases frames with
    | nil => exact .done
    | cons f k => cases f; exact .ret
  | ret => exact .ret
  | improper h => exact .improper h
  | quote => exact .quote
  | missingQuote => exact .missingQuote
  | improperQuote h => exact .improperQuote h
  | resolve hx hv => exact .resolve hx hv
  | unbound hx hv => exact .unbound hx hv
  | thunk h => exact .thunk h
  | literal h => exact .literal h
  | call => exact .call
  | passive h => exact .passive h
  | next h => exact .next h
  | force h => exact .force h
  | compute h => exact .compute h
  | fail h => exact .fail h

theorem single (h : Step rules rel c r) : Runs rules rel 1 c r := by
  cases r with
  | more c' => exact .step h .zero
  | done st => exact .done h
  | error e st => exact .error h

theorem runsSave (h : Runs rules rel n c r) (frames : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save frames) (r.save frames) := by
  induction h with
  | zero => exact .zero
  | done h | error h => exact single (stepSave h frames)
  | step h _ ih => exact .step (stepSave h frames) ih

theorem append (h : Runs rules rel n c (.more c')) (k : Runs rules rel m c' r) :
    Runs rules rel (n + m) c r := by
  induction n generalizing c with
  | zero => cases h; simpa using k
  | succ n ih =>
    cases h with
    | step h hs => rw [Nat.succ_add]; exact .step h (ih hs)

end Silmaril.Calculi.Forsp.Proofs
