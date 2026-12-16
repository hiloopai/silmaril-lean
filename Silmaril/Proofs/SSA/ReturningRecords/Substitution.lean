module

public import Silmaril.Proofs.SSA.ReturningRecords.Records
import Silmaril.SSA.BasePreservation.Tightening.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Reconstruct equations under arbitrary substitution. Intermediates
in the supplied derivation need not use the heap fragment. -/

public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std HeapTypicality BaseStructure BasePreservation BaseRuleRepair
open Silmaril.SSA.AssertionCompleteness (realize fragment)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {P : Assn (model N) Γ} {r s : Reg sig Γ l} {t u : Lbl sig Γ l k}

private theorem heap_subst {p : sig.CTy} {v : LTm sig Γ l p} (h : HeapProgram v)
    (σ : Subst Γ Δ) : HeapProgram (v.subst σ) := by
  induction v generalizing Δ <;> simp_all [HeapProgram, fragment, LTm.subst]

private theorem ordinary {j} (d : On (specs N) (effects N) (fun b => Regular b ∧ NoReplace b) j)
    (σ : Subst (ctx j) Δ) : D N (subst (heapSubst N) j σ) := by
  have h := mono (R' := NoReplace) d (fun _ a => a.2)
  exact toDer (on_subst (heapSubst N) (by simp [NoReplace]) (by simp [NoReplace]) h σ (fun x => (x rfl).elim))

private theorem reg {v : Reg sig Γ l} (d : D N (.reg .part L (realize (model N) v) P Fx.none))
    (σ : Subst Γ Δ) :
    D N (.reg .part (L.substS σ) (realize (model N) (v.subst σ)) (P.substS σ) Fx.none) := by
  rw [subst_real, ← embedded]
  rw [← embedded] at d
  exact ordinary (Tightening.regular_reg d) σ

private theorem lab {v : Lbl sig Γ l k}
    (d : D N (.lab .part L (realize (model N) v) (M.set .none))) (σ : Subst Γ Δ) :
    D N (.lab .part (L.substS σ) (realize (model N) (v.subst σ)) ((M.substS σ).set .none)) := by
  rw [subst_real, ← embedded, ← subst_set]
  rw [← embedded] at d
  have h := Tightening.regular_lab d
  rw [LTyR.set_set] at h
  exact ordinary h σ

theorem substitute_reg (σ : Subst Γ Δ) (hr : HeapProgram r) (hs : HeapProgram s)
    (ret : ReturnsFrom r P) (d : D N (.eqReg L (realize (model N) r) (realize (model N) s) P)) :
    D N (.eqReg (L.substS σ) ((realize (model N) r).subst σ) ((realize (model N) s).subst σ)
      (P.substS σ)) := by
  obtain ⟨a,b⟩ := Endpoints.region (fun _ _ _ _ h => h) d
  rw [← subst_real, ← subst_real]
  apply decides (heap_subst hr σ) (heap_subst hs σ) (reg a σ) (reg b σ)
  · intro δ h
    rw [subst_real, RTm.den_subst]
    exact ret _ h
  · intro δ w hw
    rw [subst_real, subst_real, RTm.den_subst, RTm.den_subst]
    exact agree d _ _ hw

private theorem entries (M : LTyR (model N) Γ k) (σ : Subst Γ Δ) (δ : (model N).env Δ)
    (x : (model N).lab k) : (M.substS σ).at δ x = M.at ((model N).substEnv σ δ) x :=
  congrArg (fun Q => {w | (x,w) ∈ Q}) (LTyR.post_substS M σ δ)

theorem substitute_lab (σ : Subst Γ Δ) (ht : HeapProgram t) (hu : HeapProgram u)
    (ret : ReturnsOn t M) (d : D N (.eqLab L (realize (model N) t) (realize (model N) u) M)) :
    TypedEquation (specs N) (effects N) (L.substS σ) ((realize (model N) t).subst σ)
      ((realize (model N) u).subst σ) (M.substS σ) := by
  obtain ⟨a,b⟩ := Endpoints.label (fun _ _ _ _ h => h) d
  rw [← subst_real, ← subst_real]
  refine ⟨lab a σ, lab b σ, of_bare (heap_subst ht σ) (heap_subst hu σ) (lab a σ) (lab b σ) ?_ ?_⟩
  · intro δ x
    rw [entries, subst_real, RTm.den_subst]
    exact ret _ x
  · intro δ x w
    rw [entries, subst_real, subst_real, RTm.den_subst, RTm.den_subst]
    exact fun hw => (sound d).2.2 _ _ _ hw _ _ (SepAlg.join_emp w)

end SSA.ReturningRecords.Proofs
