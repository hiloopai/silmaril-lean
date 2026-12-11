module

public import Silmaril.Logic.Lem.Datatype.Link.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs

theorem field_spec {H : Header} {G : Group H} {k : Elaboration.Key} {f : G.FieldId}
    (h : G.field? k = some f) :
    (G.body f.index).record? = some f.record ∧ H.modulePath ++ [f.record.label f.slot] = k := by
  obtain ⟨i, _, found⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, hr, slot⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨j, hj, eq⟩ := Option.bind_eq_some_iff.mp slot
  cases Option.some.inj eq
  have name := List.find?_some hj
  exact ⟨hr, beq_iff_eq.mp name⟩

end Silmaril.Logic.Lem.Datatype.Group.Proofs
