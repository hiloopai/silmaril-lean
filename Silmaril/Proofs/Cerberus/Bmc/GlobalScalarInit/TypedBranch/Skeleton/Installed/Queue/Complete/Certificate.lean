module

public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Checks
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Model

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
open Silmaril.Logic.Smt Relations

private theorem prior_truth : Satisfied model chosen combined := by
  intro r hr
  rw [old r hr]
  exact Relations.certified.2.2.2.2.2 r hr

theorem full : Satisfied model chosen allRows := by
  intro r hr
  simp only [allRows,List.mem_append] at hr
  rcases hr with ((((h|h)|h)|h)|h)|h
  · exact scalar_truth r h
  · exact prior_truth r (List.mem_of_mem_take h)
  · exact loaded_truth r (List.mem_append_left _ h)
  · exact prior_truth r (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · exact loaded_truth r (List.mem_append_right _ h)
  · exact prior_truth r (List.mem_of_mem_drop (List.mem_of_mem_drop h))

theorem lookup : Truth (allRows.map Prod.snd) := by
  intro i
  have index := List.getElem?_range i.isLt
  rw [← order,List.getElem?_map] at index
  obtain ⟨r,hit,_⟩ := Option.map_eq_some_iff.mp index
  obtain ⟨e,ok,h⟩ := full r (List.mem_of_getElem? hit)
  exact ⟨r.2,e,by rw [List.getElem?_map,hit]; rfl,ok,h⟩

theorem transport {ins gen ds : List SE} (h : attached ins gen ds = true) :
    ins = allRows.map Prod.snd ∧ ds = displayRows.map Prod.snd ∧ Ordered ins gen ds ∧ Truth ins := by
  obtain ⟨rfl,rfl,ordered⟩ := of_decide_eq_true h
  exact ⟨rfl,rfl,ordered,lookup⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
