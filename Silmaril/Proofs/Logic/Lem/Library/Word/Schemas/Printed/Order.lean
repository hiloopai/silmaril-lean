module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order.Proofs
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss}

theorem selected {owner R rows ts n b} (ok : Ordered d owner R rows)
    (src : InSources d.source.inputs [owner] (.claim .assertion ts n b))
    (sel : Elaboration.selected t (claimTargets .assertion ts)) :
    ∃ xs ∈ rows, R n.val xs ∧ ∀ m : Shallow.NamedClaim d.development [owner,n.val], m.claim.source = b := by
  obtain ⟨q, mem, name, kind, body⟩ := d.development.claimed src sel
  obtain ⟨nd, all⟩ := ok
  have key : q.key = [owner, n.val] := name
  have member : n.val ∈ keys d owner := List.mem_filterMap.mpr ⟨q, mem, by simp [key?, kind, key]⟩
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  have hr : i < rows.length := all.length_eq ▸ hi
  have h : R (keys d owner)[i] rows[i] := all.get hi hr
  rw [eq] at h
  refine ⟨_, List.getElem_mem hr, h, ?_⟩
  intro m
  have hm := d.development.obligation_mem (List.mem_of_find?_eq_some m.found)
  have eq := List.inj_on_of_nodup_map nd hm mem (m.key_eq.trans key.symm)
  exact (congrArg Obligation.source eq).trans body

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order.Proofs
