module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Batch

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Proofs
open Core Elaboration CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss}
variable {c : Linked.Certificate d} {C : Linked.Ctors d c.shapes}

theorem value {a} {u : Closed (world d).frag a} {p}
    (h : Aligned d c C u p) : readValue d c C p = eval d u := by
  induction h with
  | bool => rfl
  | role r => exact (embed_eq d c C _).trans ((r.template d c C).law _).symm
  | number _ _ _ _ _ eq => exact (embed_eq d c C _).trans eq
  | app _ _ f x => exact congr f x

theorem selected {rd rows ts n b} (ok : (check d c C rd rows).isOk)
    (src : InSources d.source.inputs ["Word"] (.claim .assertion ts n b))
    (sel : Elaboration.selected t (claimTargets .assertion ts)) :
    ∃ xs ∈ rows, ∃ m : Match d c C n.val xs, m.source.claim.source = b ∧ m.source.claim.run = true := by
  obtain ⟨q, mem, name, kind, body⟩ := d.development.claimed src sel
  obtain ⟨nd, all⟩ := ordered d c C ok
  have key : q.key = ["Word", n.val] := name
  have member : n.val ∈ keys d := List.mem_filterMap.mpr ⟨q, mem, by simp [key?, kind, key]⟩
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  have hr : i < rows.length := all.length_eq ▸ hi
  have h : Verified d c C (keys d)[i] rows[i] := all.get hi hr
  rw [eq] at h
  obtain ⟨m, yes⟩ := h
  have hm := d.development.obligation_mem (List.mem_of_find?_eq_some m.source.found)
  have eq := List.inj_on_of_nodup_map nd hm mem (m.source.key_eq.trans key.symm)
  exact ⟨_, List.getElem_mem hr, m, (congrArg Obligation.source eq).trans body, yes⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Proofs
