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

/-- For a hypothetical nonempty sibling list whose actual children are fixed and
already seen, production preserves `seen` and `out`, increments `leaves` per
child, and reports the first budget error. This does not establish reachability
or permit eliminating a production subtree. -/
theorem visitRegions_fixed_seen_nonempty
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (rest : List (String × VarInfo)) (rs : List Region)
    (ρ : Config) (st : SearchState)
    (hchild : ∀ r ∈ rs, ∃ v, fixedOutcomes conds ((x, r) :: ρ) = some v ∧
      st.seen.contains (conds.map (eval vs (fillFirst rest ((x, r) :: ρ)))) = true)
    (hne : rs ≠ []) :
    visit.visitRegions vs conds cap budget x rest rs ρ st =
      if budget < st.leaves + 1 then .error (.budget (st.leaves + 1))
      else if budget < st.leaves + rs.length then .error (.budget (budget + 1))
      else .ok { st with leaves := st.leaves + rs.length } :=
  Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting.visitRegions_fixed_seen_nonempty
    vs conds cap budget x rest rs ρ st hchild hne

end Silmaril.Wasm.Wax.Full.Conditions
