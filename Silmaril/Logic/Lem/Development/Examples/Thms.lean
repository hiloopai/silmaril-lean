module

public import Silmaril.Logic.Lem.Development.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Development.Examples

/-! # Exact models and two obstructions to dropping an obligation -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Open

open Core

theorem imported_models :
    imported.admitted = Set.range (fun b => join (runtime base) (table b)) :=
  Proofs.imported_models

theorem models : env.contract.admitted = Set.range model := Proofs.models

def witness (b : Bool) : env.Model := ⟨model b, models.symm ▸ Set.mem_range_self b⟩

theorem input_iff (b : Bool) : premise.holds (model b) ↔ b = true :=
  ⟨fun h => by cases b <;> exact h Fin.elim0 (fun i => i.elim0), fun h _ _ => by cases h; rfl⟩

theorem output_iff (b : Bool) : conclusion.holds (model b) ↔ b = true :=
  ⟨fun h => by cases b <;> exact h Fin.elim0 (fun _ => false), fun h _ _ => by cases h; rfl⟩

theorem consequence : (plain.room env).Entails {premise} conclusion := by
  rintro ⟨M, hM⟩ hp
  obtain ⟨b, rfl⟩ := (Set.ext_iff.mp models M).mp hM
  exact (output_iff b).mpr ((input_iff b).mp (hp _ rfl))

theorem premise_needed : ¬ (plain.room env).Entails ∅ conclusion :=
  fun h => Bool.false_ne_true ((output_iff false).mp (h (witness false) (fun _ hp => hp.elim)))

/-- A later pinned primitive discards the identity implementation. The
extended room is inhabited but validates the old conclusion without its premise. -/
theorem pin_strengthens {v : Elaboration.World} (e : Elaboration.Extension env.world v)
    (h : installs e = true) :
    let S := Signature.mk v (follow pinned e env.contract)
    Nonempty S.Model ∧ (plain.room S).Entails ∅ (conclusion.map e.hom) := by
  refine ⟨⟨⟨runtime v, (runtime_admitted e _).mpr (witness true).property⟩⟩, fun N _ => ?_⟩
  exact (conclusion.holds_map _ _).mpr (((installed_models e _ h _).mp N.property).2.symm ▸
    (runtime_reduct e).symm ▸ (output_iff true).mpr rfl)

/-- Pinning just one private slot already gives a nonconservative extension. -/
theorem pin_not_conservative :
    let e := Elaboration.Extension.install env.world auxiliary rfl
    let S := Signature.mk _ (follow pinned e env.contract)
    Nonempty S.Model ∧ (plain.room S).Entails ∅ (conclusion.map e.hom) ∧
      ¬ (plain.room env).Entails ∅ conclusion := by
  obtain ⟨h, holds⟩ := pin_strengthens (.install env.world auxiliary rfl) rfl
  exact ⟨h, holds, premise_needed⟩

/-- Keeping the input true but assigning the identity independently to
the defined symbol violates its implementation obligation. -/
def independent : Interpretation env.frag := join (join (runtime base) (table true)) (table false)

theorem definition_needed : ¬ (Core.plain.room env.frag).Entails {premise} conclusion := by
  intro h
  have ht : premise.holds independent := fun _ _ => rfl
  exact Bool.false_ne_true (h independent (fun _ hp => hp ▸ ht) Fin.elim0 (fun _ => false))

theorem alternate_at_runtime : Lem.ToHOL.family.holds (runtime imports) alternateLaw :=
  saved_holds alternate

/-- The saved inline expansion fails for the identity implementation. -/
theorem alternate_fails : ∃ M ∈ imported.admitted, ¬ Lem.ToHOL.family.holds M alternateLaw := by
  let M := join (runtime base) (table false)
  refine ⟨M, imported_models.symm ▸ Set.mem_range_self _, fun h => ?_⟩
  exact Bool.false_ne_true (congrFun ((body_equation_iff M alternate.sym alternate.term).mp h Fin.elim0) false)

end Silmaril.Logic.Lem.Development.Examples.Open
