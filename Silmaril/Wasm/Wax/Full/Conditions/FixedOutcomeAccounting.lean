module

public import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

theorem visit_fixed_seen_cons
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hseen : st.seen.contains
      (conds.map (eval vs (fillFirst ((x, i) :: rest) ρ))) = true)
    (hbudget : st.leaves + 1 ≤ budget) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      .ok { st with leaves := st.leaves + 1 } :=
  Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting.visit_fixed_seen_cons
    vs conds cap budget x i rest ρ st v hfixed hseen hbudget

theorem visit_fixed_budget_error_cons
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hbudget : budget < st.leaves + 1) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      .error (.budget (st.leaves + 1)) :=
  Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting.visit_fixed_budget_error_cons
    vs conds cap budget x i rest ρ st v hfixed hbudget

end Silmaril.Wasm.Wax.Full.Conditions
