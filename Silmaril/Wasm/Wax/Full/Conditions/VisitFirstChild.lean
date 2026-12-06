module

public import Silmaril.Wasm.Wax.Full.Conditions.VisitEquations
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.VisitFirstChild

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

theorem visit_fixed_cons_stops
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (v : List Bool)
    (hfixed : fixedOutcomes conds ρ = some v) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      if st.leaves + 1 > budget then .error (.budget (st.leaves + 1))
      else remember vs conds cap (fillFirst ((x, i) :: rest) ρ)
        { st with leaves := st.leaves + 1 } :=
  Proofs.Wasm.Wax.Full.Conditions.VisitFirstChild.visit_fixed_cons_stops
    vs conds cap budget x i rest ρ st v hfixed

theorem visit_unknown_first_child
    (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) (r : Region) (rs : List Region)
    (hunknown : fixedOutcomes conds ρ = none)
    (hregions : regions i = r :: rs) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      match visit vs conds cap budget rest ((x, r) :: ρ) st with
      | .error e => .error e
      | .ok st' => visit.visitRegions vs conds cap budget x rest rs ρ st' :=
  Proofs.Wasm.Wax.Full.Conditions.VisitFirstChild.visit_unknown_first_child
    vs conds cap budget x i rest ρ st r rs hunknown hregions

theorem visit_unknown_root_first_child
    (pre : Vars) (xi : String × VarInfo) (conds : List Cond)
    (cap budget : Nat) (ρ : Config) (st : SearchState)
    (r : Region) (rs : List Region)
    (hunknown : fixedOutcomes conds ρ = none)
    (hregions : regions xi.2 = r :: rs) :
    visit (pre ++ [xi]) conds cap budget (pre ++ [xi]).reverse ρ st =
      match visit (pre ++ [xi]) conds cap budget pre.reverse
          ((xi.1, r) :: ρ) st with
      | .error e => .error e
      | .ok st' =>
        visit.visitRegions (pre ++ [xi]) conds cap budget xi.1 pre.reverse rs ρ st' :=
  Proofs.Wasm.Wax.Full.Conditions.VisitFirstChild.visit_unknown_root_first_child
    pre xi conds cap budget ρ st r rs hunknown hregions

end Silmaril.Wasm.Wax.Full.Conditions
