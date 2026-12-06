module

public import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem visit_fixed_seen_cons
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hseen : st.seen.contains
      (conds.map (eval vs (fillFirst ((x, i) :: rest) ρ))) = true)
    (hbudget : st.leaves + 1 ≤ budget) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      .ok { st with leaves := st.leaves + 1 } := by
  rw [visit_cons_equation, hfixed]
  simp [Nat.not_lt.mpr hbudget, remember, hseen]

theorem visit_fixed_budget_error_cons
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hbudget : budget < st.leaves + 1) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      .error (.budget (st.leaves + 1)) := by
  rw [visit_cons_equation, hfixed]
  simp [hbudget]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
