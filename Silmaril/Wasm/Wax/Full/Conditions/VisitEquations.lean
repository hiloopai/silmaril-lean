module

public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.VisitEquations

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

theorem visit_nil_equation (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (ρ : Config) (st : SearchState) :
    visit vs conds cap budget [] ρ st =
      match fixedOutcomes conds ρ with
      | some _ =>
        let ρ := fillFirst [] ρ
        let leaves := st.leaves + 1
        if leaves > budget then .error (.budget leaves)
        else remember vs conds cap ρ { st with leaves }
      | none =>
        let leaves := st.leaves + 1
        if leaves > budget then .error (.budget leaves)
        else remember vs conds cap ρ { st with leaves } :=
  Proofs.Wasm.Wax.Full.Conditions.VisitEquations.visit_nil_equation
    vs conds cap budget ρ st

theorem visit_cons_equation (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (i : VarInfo) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) :
    visit vs conds cap budget ((x, i) :: rest) ρ st =
      match fixedOutcomes conds ρ with
      | some _ =>
        let ρ := fillFirst ((x, i) :: rest) ρ
        let leaves := st.leaves + 1
        if leaves > budget then .error (.budget leaves)
        else remember vs conds cap ρ { st with leaves }
      | none => visit.visitRegions vs conds cap budget x rest (regions i) ρ st :=
  Proofs.Wasm.Wax.Full.Conditions.VisitEquations.visit_cons_equation
    vs conds cap budget x i rest ρ st

theorem visitRegions_nil_equation (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (rest : List (String × VarInfo))
    (ρ : Config) (st : SearchState) :
    visit.visitRegions vs conds cap budget x rest [] ρ st = .ok st :=
  Proofs.Wasm.Wax.Full.Conditions.VisitEquations.visitRegions_nil_equation
    vs conds cap budget x rest ρ st

theorem visitRegions_cons_equation (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (x : String) (rest : List (String × VarInfo)) (r : Region) (rs : List Region)
    (ρ : Config) (st : SearchState) :
    visit.visitRegions vs conds cap budget x rest (r :: rs) ρ st =
      match visit vs conds cap budget rest ((x, r) :: ρ) st with
      | .error e => .error e
      | .ok st' => visit.visitRegions vs conds cap budget x rest rs ρ st' :=
  Proofs.Wasm.Wax.Full.Conditions.VisitEquations.visitRegions_cons_equation
    vs conds cap budget x rest r rs ρ st

end Silmaril.Wasm.Wax.Full.Conditions
