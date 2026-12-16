module

public import Silmaril.SSA.NativeEquations.Decisions.Terms
public import Silmaril.SSA.LexEquations.Region.Thms
import Silmaril.Proofs.SSA.NativeEquations.DecisionRegions

/-! # Reflection on recursive branching CFGs with a marked beginning of each round -/

public section

namespace SSA.NativeEquations.Decisions

open Silmaril.Isotope.LambdaSSA

attribute [local instance] types

variable {E : Type} {b c : Body E}

theorem isPaper (b : Body E) : LexEquations.IsPaper (lexical b) := Proofs.isPaper b

/-- (E3) in both directions on recursive binary decisions. -/
theorem lexical_reflection :
    Rgn.Eqv (lexical b) (lexical c) ↔ LexEquations.RegionEq (lexical b) (lexical c) :=
  ⟨fun h => (inherited_iff.mp h) ▸ .refl _ (isPaper b), LexEquations.RegionEq.sound⟩

theorem region_typed (b : Body E) : Region.HasType [] (region b) [U] := Proofs.region_typed b

/-- Native jumps to exit zero preserve the whole source action tree. -/
theorem evaluate_eq (b : Body E) :
    evaluate b = Tree.bind ((model E).interp (source b) ())
      (fun _ => Tree.ret (0, Silmaril.Isotope.Value.unit)) := by
  rw [interp_source]
  exact Proofs.evaluate_eq b

/-- Both replies, the outward transfer and the back edge are observable in
a lawful model of the complete native equations. -/
theorem complete_iff : Complete.Eqv [] (region b) (region c) [U] ↔ b = c :=
  ⟨Proofs.complete_necessary, fun h => h ▸ Complete.eqv_of_paper (.refl (region_typed b))⟩

theorem paper_iff : Region.Paper.Eqv [] (region b) (region c) [U] ↔ b = c :=
  ⟨fun h => complete_iff.mp (Complete.eqv_of_paper h), fun h => h ▸ .refl (region_typed b)⟩

theorem inherited_iff_complete :
    Rgn.Eqv (lexical b) (lexical c) ↔ Complete.Eqv [] (region b) (region c) [U] :=
  inherited_iff.trans complete_iff.symm

theorem inherited_iff_paper :
    Rgn.Eqv (lexical b) (lexical c) ↔ Region.Paper.Eqv [] (region b) (region c) [U] :=
  inherited_iff.trans paper_iff.symm

end SSA.NativeEquations.Decisions
