module

public import Silmaril.Logic.Lem.Development.Examples.Mixed.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms

public section

namespace Silmaril.Logic.Lem.Development.Examples.Mixed.Proofs

open Core Open

theorem reaches (I : TypeModel) (Q : Set (Interpretation last.frag)) :
    generic base I ∈ canExtend policy path Q ↔ generic last I ∈ Q := by
  constructor
  · rintro ⟨a, _, b, ⟨⟨J, eq⟩, _⟩, hq⟩
    have e : J = I := congrArg Interpretation.types eq
    exact e ▸ eq.symm ▸ hq
  · intro h
    exact ⟨@table I true, ⟨Set.mem_univ _, fun _ h => h.elim⟩,
      @table I false, ⟨⟨I, rfl⟩, fun _ h => h.elim⟩, h⟩

theorem prefix_admits (I : TypeModel) : rejected I ∈ (follow policy first (standard base)).admitted := by
  apply (define_iff (Elaboration.define body) _ _).mpr
  refine ⟨?_, rfl⟩
  change join _ _ ∈ ((standard base).extend Hom.left (policy input)).admitted
  erw [Contract.admitted_extend]
  exact ⟨⟨⟨I, rfl⟩, fun _ h => h.elim⟩, Set.mem_univ _, fun _ h => h.elim⟩

theorem not_covers : ¬ Covers policy path (standard base) := by
  intro h
  obtain ⟨a, ⟨I, eq⟩, _⟩ := h.2 _ (prefix_admits TypeModel.unit)
  have same := congrArg (fun N : Interpretation last.frag =>
    (show Bool from N.terms unary (.inl (.inr .fresh)) Fin.elim0 false)) eq
  exact Bool.false_ne_true same.symm

end Silmaril.Logic.Lem.Development.Examples.Mixed.Proofs
