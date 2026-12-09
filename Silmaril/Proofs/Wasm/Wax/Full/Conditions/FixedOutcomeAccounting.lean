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


theorem visit_fixed_seen
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (vars : List (String × VarInfo)) (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hseen : st.seen.contains (conds.map (eval vs (fillFirst vars ρ))) = true)
    (hbudget : st.leaves + 1 ≤ budget) :
    visit vs conds cap budget vars ρ st = .ok { st with leaves := st.leaves + 1 } := by
  cases vars with
  | nil =>
    rw [visit_nil_equation, hfixed]
    simp [Nat.not_lt.mpr hbudget, remember, hseen]
  | cons p rest =>
    obtain ⟨x, i⟩ := p
    exact visit_fixed_seen_cons vs conds cap budget x i rest ρ st v hfixed hseen hbudget

theorem visit_fixed_budget_error
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (vars : List (String × VarInfo)) (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v)
    (hbudget : budget < st.leaves + 1) :
    visit vs conds cap budget vars ρ st = .error (.budget (st.leaves + 1)) := by
  cases vars with
  | nil =>
    rw [visit_nil_equation, hfixed]
    simp [hbudget]
  | cons p rest =>
    obtain ⟨x, i⟩ := p
    exact visit_fixed_budget_error_cons vs conds cap budget x i rest ρ st v hfixed hbudget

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
      else .ok { st with leaves := st.leaves + rs.length } := by
  induction rs generalizing st with
  | nil => cases hne rfl
  | cons r rs ih =>
    obtain ⟨v, hfixed, hseen⟩ := hchild r (by simp)
    rw [visitRegions_cons_equation]
    by_cases hbudget : budget < st.leaves + 1
    · simp [visit_fixed_budget_error vs conds cap budget rest ((x, r) :: ρ) st v hfixed hbudget,
        hbudget]
    · have hfit : st.leaves + 1 ≤ budget := by omega
      simp only [visit_fixed_seen vs conds cap budget rest ((x, r) :: ρ) st v hfixed hseen hfit]
      cases rs with
      | nil =>
        change visit.visitRegions vs conds cap budget x rest [] ρ
            { st with leaves := st.leaves + 1 } = _
        rw [visitRegions_nil_equation]
        simp [hbudget]
      | cons r' rs' =>
        have htail : ∀ q ∈ r' :: rs', ∃ v,
            fixedOutcomes conds ((x, q) :: ρ) = some v ∧
              ({ st with leaves := st.leaves + 1 }).seen.contains
                (conds.map (eval vs (fillFirst rest ((x, q) :: ρ)))) = true := by
          intro q hq
          obtain ⟨v, hv, hs⟩ := hchild q (by simp [hq])
          exact ⟨v, hv, by simpa using hs⟩
        change visit.visitRegions vs conds cap budget x rest (r' :: rs') ρ
            { st with leaves := st.leaves + 1 } = _
        rw [ih (st := { st with leaves := st.leaves + 1 }) htail (by simp)]
        simp [hbudget, Nat.add_comm, Nat.add_left_comm]
        by_cases h2 : budget < st.leaves + 2
        · have hEq : budget = st.leaves + 1 := by omega
          simp [hEq]
        · simp [h2]


end Silmaril.Proofs.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
