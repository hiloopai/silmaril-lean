module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites

open CoreAdapter (Path)
open Preexec.ActionMap.Writes (Entry install install_mem roles step_ids_roles)

theorem initializerProof (emit : Path → Option Nat) (initialTid tid : Int) (a b : Nat)
    (ha : emit (Stage.path .create) = some a) (hb : emit (Stage.path .store) = some b) (nd : a ≠ b) :
    ∃ m, initializer emit initialTid tid = some m ∧ roles m a = some ⟨a,initialTid⟩ ∧
      roles m b = some ⟨b,tid⟩ := by
  let ca : Entry := ⟨⟨a,initialTid⟩,true⟩
  let cb : Entry := ⟨⟨b,tid⟩,true⟩
  let seed := install (fun _ => none) [ca,cb]
  have uq : ([ca,cb].map (fun x => x.role.id)).Nodup := by simpa [ca,cb] using nd
  have caRole : roles seed a = some ⟨a,initialTid⟩ := install_mem _ _ ca (by simp) uq
  have cbRole : roles seed b = some ⟨b,tid⟩ := install_mem _ _ cb (by simp) uq
  have cover (k : Preexec.ActionMap.Writes.Map) (same : roles k = roles seed) (i : Nat) (h : i = a ∨ i = b) :
      ∃ x, roles k i = some x ∧ x.id = i := by
    rw [same]
    rcases h with rfl | rfl
    · exact ⟨_,caRole,rfl⟩
    · exact ⟨_,cbRole,rfl⟩
  obtain ⟨s₁,h₁,e₁⟩ := step_ids_roles seed true [b] [] (fun i hi => cover seed rfl i (Or.inr (by simpa using hi)))
  obtain ⟨s₂,h₂,e₂⟩ := step_ids_roles s₁ true [] [b] (fun i hi => cover s₁ e₁ i (Or.inr (by simpa using hi)))
  obtain ⟨s₃,h₃,e₃⟩ := step_ids_roles s₂ true [a] [b] (fun i hi => cover s₂ (e₂.trans e₁) i (by simpa using hi))
  refine ⟨s₃,?_,by rw [e₃,e₂,e₁,caRole],by rw [e₃,e₂,e₁,cbRole]⟩
  simp only [initializer,ha,hb,Option.bind_eq_bind,Option.bind_some,ite_eq_right nd]
  change (Preexec.ActionMap.Writes.stepIds seed true [b] []).bind _ = some s₃
  simp [h₁,h₂,h₃]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites
