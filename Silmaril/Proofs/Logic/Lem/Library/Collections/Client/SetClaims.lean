module

public import Silmaril.Logic.Lem.Shallow.Focused

/-! # Lookup of statements in a proved list of claim views -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.SetClaims.Proofs
open Elaboration

theorem uniform (xs : List Shallow.ClaimView) (k : Key) (ok : ∀ x ∈ xs, x.statement) :
    Shallow.ClaimView.lookup xs k = if k ∈ xs.map Shallow.ClaimView.key then some True else none := by
  induction xs with
  | nil => simp [Shallow.ClaimView.lookup]
  | cons x xs ih =>
    by_cases e : x.key = k
    · simp [Shallow.ClaimView.lookup, e, ok x (by simp)]
    · simpa [Shallow.ClaimView.lookup, e, Ne.symm e] using ih (fun y h => ok y (List.mem_cons_of_mem _ h))

end Silmaril.Logic.Lem.Library.Collections.Client.SetClaims.Proofs
