module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Batch

public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs
open Elaboration

variable {r I fs base} {d : DevelopmentWith r I fs} {s : Source.Inputs d.world base}

theorem obligation {rows} (ok : (check d s rows).isOk)
    {q : Obligation d.world} (mem : q ∈ d.obligations) (on : included q.key) :
    ∃ xs ∈ rows, ∃ o : Observation d s q.key xs, o.named.claim.obligation = q ∧ eval o.term = true := by
  obtain ⟨nd, all⟩ := ordered d s ok
  have hq : q ∈ obligations d := List.mem_filter.mpr ⟨mem,on⟩
  have hk : q.key ∈ keys d := List.mem_map_of_mem hq
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hk
  have hr : i < rows.length := all.length_eq ▸ hi
  have h : Verified d s (keys d)[i] rows[i] := all.get hi hr
  rw [e] at h
  obtain ⟨o,yes⟩ := h
  have he : o.named.claim.obligation.key = q.key := o.named.key_eq
  have ho : o.named.claim.obligation ∈ obligations d :=
    List.mem_filter.mpr ⟨d.obligation_mem (List.mem_of_find?_eq_some o.named.found),he.symm ▸ on⟩
  exact ⟨_,List.getElem_mem hr,o,List.inj_on_of_nodup_map nd ho hq he,yes⟩
end Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs
