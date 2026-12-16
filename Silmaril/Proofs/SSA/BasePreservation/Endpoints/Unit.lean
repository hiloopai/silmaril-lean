module

public import Silmaril.Proofs.SSA.BasePreservation.Endpoints.Slots
public import Silmaril.Proofs.SSA.BasePreservation.Endpoints.Beta
import Silmaril.SSA.BasePreservation.RootBeta.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms

/-! Reflect region equations through constant labels with unit domain. -/

public section

namespace SSA.BasePreservation.Endpoints.Proofs

open Ref Nom SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}

private theorem term_id {X : sig.CTy} (r : RTm (model N) Γ l X) : r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

private theorem cancel (r : RTm (model N) Γ l .reg) : (r.wk (A := .unit)).subst₁ .unit = r := by
  rw [RTm.subst₁, wk_eq_subst, subst_subst, Subst.wk_comp_cons, term_id]

theorem unit_iff (φ : Fx) :
    Proven (.eqReg L r s P) ↔ Proven (.eqLab L (.lam r.wk) (.lam s.wk) (.arr .unit P.wk φ)) := by
  refine ⟨fun e => .congLam (weaken_nameFree (heapSubst N) e .unit (fun a => supp_punit a)), ?_⟩
  intro h
  have e := Der.congApp (v := .unit) (v' := .unit) h (fun _ => rfl)
  obtain ⟨hr, hs⟩ := region (S := specs N) (fun _ _ _ _ h => h) e
  have a := (RootBeta.ValueStep.contract (.arrow r.wk .unit) hr).2
  have b := (RootBeta.ValueStep.contract (.arrow s.wk .unit) hs).2
  rw [cancel] at a b
  exact .transReg (.symmReg a) (.transReg e b)

private theorem unit_wk (r : RTm (model N) Γ l .reg) :
    (RTm.lam (A := .unit) r.wk).wk (A := slot) = RTm.lam ((r.wk (A := slot)).wk) := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]

theorem unit_test :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        let j : Site.J N := .eqLab L (.lam r.wk) (.lam s.wk) (.arr .unit P.wk .none)
        Proven j → Proven (wk slot j)) := by
  refine ⟨fun h _ _ _ _ _ _ => h _ slot, fun h => single_sort.mpr ?_⟩
  intro Γ l L r s P d
  apply (unit_iff .none).mpr
  have f := h ((unit_iff .none).mp d)
  simp only [wk, unit_wk] at f
  exact f

end SSA.BasePreservation.Endpoints.Proofs
