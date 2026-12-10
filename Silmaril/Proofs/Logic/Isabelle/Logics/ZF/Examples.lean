module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Examples

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF

theorem inhabited_infinite : system.derives [] ⟨0, [], .ex (mem (.var 0) inf)⟩ := by
  let P : FOL.Formula 1 := mem (.var 0) inf
  let t : system.Proof := .infer .infinity ⟨0, [], infinity⟩ []
  let u : system.Proof := .infer (.fol .conjunct1) ⟨0, [], mem zero inf⟩ [t]
  have hi : P.inst zero = mem zero inf := by
    unfold P mem FOL.Formula.inst
    simp only [FOL.Formula.subst]
    congr 1
    funext i
    have : i = 0 ∨ i = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
    rcases this with rfl | rfl
    · rfl
    · change (inf (k := 1)).subst _ = inf
      unfold inf
      simp only [Silmaril.Logic.Institution.Examples.UFOL.Term.subst]
      congr 1
      exact Subsingleton.elim _ _
  refine ⟨.infer (.fol .exI) ⟨0, [], .ex P⟩ [u], .infer ?_ ?_, rfl⟩
  · change Step _ [⟨0, [], mem zero inf⟩] _
    rw [← hi]
    exact .fol (.exI zero)
  · simp only [List.forall_mem_singleton]
    refine .infer (.fol .conjunct1) ?_
    simp only [List.forall_mem_singleton]
    exact .infer .infinity (by simp)

theorem not_fol_inhabited_infinite : ¬ FOL.system.derives [] ⟨0, [], .ex (mem (.var 0) inf)⟩ := by
  intro d
  let M : FOL.Model := ⟨Unit, ⟨()⟩, fun _ _ => (), fun _ _ => False⟩
  obtain ⟨_, h⟩ := FOL.sound d M (by simp) Fin.elim0 (by simp)
  exact h

theorem guarded {k l} (a b : FOL.Term k) (P : FOL.Formula (l + 2)) (σ : Fin l → FOL.Term k) :
    system.derives [] ⟨k, [], (functional a P σ).imp (replacement a b P σ)⟩ := by
  let g := functional a P σ
  let q := replacement a b P σ
  let t : system.Proof := .infer (.fol .hyp) ⟨k, [g], g⟩ []
  let u : system.Proof := .infer .replacement ⟨k, [g], q⟩ [t]
  refine ⟨.infer (.fol .impI) ⟨k, [], g.imp q⟩ [u], .infer (.fol .impI) ?_, rfl⟩
  simp only [List.forall_mem_singleton]
  refine .infer .replacement ?_
  simp only [List.forall_mem_singleton]
  exact .infer (.fol (.hyp (List.mem_singleton_self _))) (by simp)

theorem not_unguarded :
    let P : FOL.Formula 2 := .eq (.var 0) (.var 0)
    ¬ system.derives [] ⟨0, [], replacement inf (primReplace inf P ![]) P ![]⟩ := by
  intro P d
  let A := algebra (Silmaril.Logic.SetTheory.zf_zfset.{0} (V := Fin 4))
  let t : FOL.Term 0 := primReplace inf P ![]
  have h : FOL.holds (model A) Fin.elim0 (replacement inf t P ![]) :=
    sound d standard.{0} (by simp) Fin.elim0 (by simp)
  have hx : FOL.holds (model A) Fin.elim0 (mem t t) := h.2 ⟨A.empty, A.empty_mem, rfl⟩
  exact ZFSet.mem_irrefl _ ((holds_mem A _ t t).mp hx)

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Examples
