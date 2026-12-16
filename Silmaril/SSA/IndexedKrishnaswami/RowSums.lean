module

public import Silmaril.SSA.IndexedKrishnaswami.AdditiveRows
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RowSums

/-! # Leaf equations and inverse regroupings for the two EEC† coproducts -/

public section

namespace SSA.Indexed.EEC

open SSA.EEC (VTy Val Cmp Stoup Side VEq CEq)
open Silmaril.Proofs.SSA.IndexedKrishnaswami

variable {S : Sig} {Γ Ξ : SSA.EEC.Ctx S} {Δ : Stoup S} {n m : Nat} {w : Fin m → Nat} (U : Side S)

section Values

variable {C : VTy S.Base} (A : Fin n → VTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem nestSum_inj (i : Fin m) (j : Fin (w i)) (v : Val S Γ (A (e ⟨i, j⟩))) :
    VEq U (nestSum A e (inj A (e ⟨i, j⟩) v)) (inj (sum.rows A e) i (inj (fun k => A (e ⟨i, k⟩)) j v)) :=
  RowSums.nestSum_inj U A e i j v

theorem flattenSum_inj (i : Fin m) (j : Fin (w i)) (v : Val S Γ (A (e ⟨i, j⟩))) :
    VEq U (flattenSum A e (inj (sum.rows A e) i (inj (fun k => A (e ⟨i, k⟩)) j v))) (inj A (e ⟨i, j⟩) v) :=
  RowSums.flattenSum_inj U A e i j v

theorem nestSum_subst (σ : SSA.EEC.Subst Γ Ξ) (v : Val S Γ (sum.fold A)) :
    (nestSum A e v).subst σ = nestSum A e (v.subst σ) :=
  RowSums.nestSum_subst A e σ v

theorem flattenSum_subst (σ : SSA.EEC.Subst Γ Ξ) (v : Val S Γ (sum.fold (sum.rows A e))) :
    (flattenSum A e v).subst σ = flattenSum A e (v.subst σ) :=
  RowSums.flattenSum_subst A e σ v

theorem nestSum_congr {v v' : Val S Γ (sum.fold A)} (h : VEq U v v') :
    VEq U (nestSum A e v) (nestSum A e v') :=
  RowSums.nestSum_congr U A e h

theorem flattenSum_congr {v v' : Val S Γ (sum.fold (sum.rows A e))} (h : VEq U v v') :
    VEq U (flattenSum A e v) (flattenSum A e v') :=
  RowSums.flattenSum_congr U A e h

theorem flatten_nestSum (v : Val S Γ (sum.fold A)) :
    VEq U (flattenSum A e (nestSum A e v)) v :=
  RowSums.flatten_nestSum U A e v

theorem nest_flattenSum (v : Val S Γ (sum.fold (sum.rows A e))) :
    VEq U (nestSum A e (flattenSum A e v)) v :=
  RowSums.nest_flattenSum U A e v

end Values

section Computations

variable {C : SSA.EEC.CTy S.Base} (A : Fin n → SSA.EEC.CTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem matchSum_congr {t t' : Cmp S Γ Δ (oplus.fold A)} (h : CEq U t t')
    {k r : ∀ i, Cmp S Γ (some (A i)) C} (hr : ∀ i, CEq U (k i) (r i)) :
    CEq U (matchSum A t k) (matchSum A t' r) :=
  RowSums.matchSum_congr U A h hr

theorem choice_ext (k r : Cmp S Γ (some (oplus.fold A)) C)
    (h : ∀ i, CEq U (k.ssubst (inject A i .stoup)) (r.ssubst (inject A i .stoup)))
    (t : Cmp S Γ Δ (oplus.fold A)) : CEq U (k.ssubst t) (r.ssubst t) :=
  RowSums.choice_ext U A k r h t

theorem nestChoice_inject (i : Fin m) (j : Fin (w i)) (t : Cmp S Γ Δ (A (e ⟨i, j⟩))) :
    CEq U (nestChoice A e (inject A (e ⟨i, j⟩) t))
      (inject (oplus.rows A e) i (inject (fun k => A (e ⟨i, k⟩)) j t)) :=
  RowSums.nestChoice_inject U A e i j t

theorem flattenChoice_inject (i : Fin m) (j : Fin (w i)) (t : Cmp S Γ Δ (A (e ⟨i, j⟩))) :
    CEq U (flattenChoice A e (inject (oplus.rows A e) i (inject (fun k => A (e ⟨i, k⟩)) j t)))
      (inject A (e ⟨i, j⟩) t) :=
  RowSums.flattenChoice_inject U A e i j t

theorem nestChoice_ssubst (v : Cmp S Γ (some C) (oplus.fold A)) (t : Cmp S Γ Δ C) :
    (nestChoice A e v).ssubst t = nestChoice A e (v.ssubst t) :=
  RowSums.nestChoice_ssubst A e v t

theorem flattenChoice_ssubst (v : Cmp S Γ (some C) (oplus.fold (oplus.rows A e))) (t : Cmp S Γ Δ C) :
    (flattenChoice A e v).ssubst t = flattenChoice A e (v.ssubst t) :=
  RowSums.flattenChoice_ssubst A e v t

theorem nestChoice_congr {t t' : Cmp S Γ Δ (oplus.fold A)} (h : CEq U t t') :
    CEq U (nestChoice A e t) (nestChoice A e t') :=
  RowSums.nestChoice_congr U A e h

theorem flattenChoice_congr {t t' : Cmp S Γ Δ (oplus.fold (oplus.rows A e))} (h : CEq U t t') :
    CEq U (flattenChoice A e t) (flattenChoice A e t') :=
  RowSums.flattenChoice_congr U A e h

theorem flatten_nestChoice (t : Cmp S Γ Δ (oplus.fold A)) :
    CEq U (flattenChoice A e (nestChoice A e t)) t :=
  RowSums.flatten_nestChoice U A e t

theorem nest_flattenChoice (t : Cmp S Γ Δ (oplus.fold (oplus.rows A e))) :
    CEq U (nestChoice A e (flattenChoice A e t)) t :=
  RowSums.nest_flattenChoice U A e t

end Computations
end SSA.Indexed.EEC
