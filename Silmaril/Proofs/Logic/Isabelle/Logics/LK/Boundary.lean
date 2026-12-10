module

public import Silmaril.Logic.Isabelle.Logics.LK.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK

open Silmaril.Logic.Isabelle.Logics
open LK.Boundary
open LK0.FirstOrder (globalSat)
open Silmaril.Consequence (DerivationSystem)

theorem discharged : LK.system.derives [prem] concl :=
  ⟨.infer .monotonic concl [.assume prem],
    .infer (LK.Step.monotonic [] [] p .bot) (List.forall_mem_singleton.mpr (.assume (.head _))), rfl⟩

private theorem global_prem : globalSat Set.univ prem := by
  intro h
  obtain ⟨_, hm, hv⟩ := h (model false) (by simp) Fin.elim0 (.seq ([], [p])) (.head _) (by simp)
  rw [List.mem_singleton.mp hm] at hv
  exact (Bool.false_ne_true hv).elim

private theorem not_global_concl : ¬ globalSat Set.univ concl := by
  intro h
  have hh := h (fun _ _ _ _ hm => (List.not_mem_nil hm).elim) (model true) (by simp) Fin.elim0
  obtain ⟨_, hm, hv⟩ := hh (List.forall_mem_singleton.mpr rfl)
  rw [List.mem_singleton.mp hm] at hv
  exact hv

theorem not_discharged : ¬ LK0.FirstOrder.system.derives [prem] concl :=
  fun h => not_global_concl (DerivationSystem.derives_soundFor LK0.FirstOrder.globalSound
    _ _ h Set.univ (List.forall_mem_singleton.mpr global_prem))

theorem invalid_capture : ¬ LK.sat (model true) capture := by
  intro h
  obtain ⟨_, hm, hv⟩ := h (fun _ => false) (fun _ hm => (List.not_mem_nil hm).elim)
    (fun _ hm => (List.not_mem_nil hm).elim)
  rw [List.mem_singleton.mp hm] at hv
  exact Bool.false_ne_true (hv true).symm

end Silmaril.Proofs.Logic.Isabelle.Logics.LK
