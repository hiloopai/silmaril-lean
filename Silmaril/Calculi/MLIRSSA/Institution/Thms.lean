module

public import Silmaril.Calculi.MLIRSSA.Institution.Defs
public import Silmaril.SSA.MLIRSSA.Core

/-! Isomorphisms for the canonical pure fragments and validation beyond them. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution CategoryTheory Logic.Institution
open SSA.IndexedProducts

namespace Backend

variable (b : Backend) {S T : MLIR.Institution.Signature false}

/-- Satisfaction compares actual target exits with componentwise MLIR equality. -/
theorem satisfaction (M : BinaryModel S) (e : Equation S) :
    (b.room S).Sat ⟨M⟩ (b.sentences S e) ↔ e.Holds M.indexed := by
  change exits _ _ (b.native (b.emit e.lhs)) = exits _ _ (b.native (b.emit e.rhs)) ↔ _
  rw [native_emit, native_emit]
  exact region_agree M.indexed e.lhs e.rhs

noncomputable def comparison (S : MLIR.Institution.Signature false) :
    MLIR.Institution.institution.obj S ≅ b.room S :=
  roomIso (b.sentences S) (BinaryModel.iso S) (fun M e => b.satisfaction M.as e)

/-- Signature change reads back canonical code, renames in MLIR, and recompiles. -/
noncomputable def institution : MLIR.Institution.Signature false ⥤ Room.{0,1,1} where
  obj := b.room
  map {S T} f := (b.comparison S).inv ≫ MLIR.Institution.institution.map f ≫ (b.comparison T).hom
  map_id S := by simp
  map_comp f g := by simp [Category.assoc]

/-- The model map is ordinary binary symbol restriction, including on arrows. -/
theorem reduct (f : S ⟶ T) : (b.institution.map f).mod =
    Discrete.functor (fun M : BinaryModel T => Discrete.mk (M.reduct f)) :=
  CategoryTheory.Functor.ext (fun (M : Discrete (BinaryModel T)) =>
    congrArg Discrete.mk (BinaryModel.ofIndexed_indexed (M.as.reduct f)))

/-- Both directions commute with all MLIR sort and symbol maps. -/
noncomputable def iso : MLIR.Institution.institution (withRegions := false) ≅ b.institution :=
  NatIso.ofComponents b.comparison (fun f => by
    change _ ≫ _ = _ ≫ (b.comparison _).inv ≫ _ ≫ _
    exact ((b.comparison _).hom_inv_id_assoc _).symm)

noncomputable def institutions :
    (show CoIns from ⟨_, MLIR.Institution.institution (withRegions := false)⟩) ≅
      (show CoIns from ⟨_, b.institution⟩) :=
  coInsIso b.iso

/-- Only a comorphism into the larger syntax admitting isolated regions. -/
noncomputable def isolated :
    Inst.CoHom ⟨_, b.institution⟩ ⟨_, MLIR.Institution.institution (withRegions := true)⟩ :=
  ⟨MLIR.Institution.Signature.withRegions, b.iso.inv ≫ includeRegionless⟩

/-- Operation expansions need not be invertible. Their semantic reduct still validates
compiled target equations in every binary model. -/
theorem validate_interpretation (f : Interpretation S T) (M : BinaryModel T) (e : Equation S) :
    (b.room T).Sat ⟨M⟩ (b.sentences T (f.equation e)) ↔ e.Holds (f.reduct M.indexed) :=
  (b.satisfaction M _).trans (f.satisfaction M.indexed e)

/-- Restrict any isolated dialect and its models, embedding canonical core equations. -/
noncomputable def coreMorphism :
    Inst.Hom ⟨_, MLIR.Institution.institution (withRegions := true)⟩ ⟨_, b.institution⟩ :=
  ⟨core, CategoryTheory.Functor.whiskerLeft core b.isolated.ρ ≫
    CategoryTheory.Functor.whiskerRight inclusion MLIR.Institution.institution⟩

/-- A core producer may expand into target expressions containing isolated regions. -/
theorem validate_expansion {U V : MLIR.Institution.Signature true} (f : Interpretation U V)
    (M : Model V) (e : Equation (core.obj U)) :
    (f.equation (embed e)).Holds M ↔
      (b.room (core.obj U)).Sat ⟨BinaryModel.ofIndexed (restrict (f.reduct M))⟩
        (b.sentences _ e) := by
  rw [b.satisfaction, BinaryModel.indexed_ofIndexed, f.satisfaction, holds_embed]

end Backend

/-- Direct comparison of the two canonical SSA presentations. -/
noncomputable def intrinsicLambdaSSA :
    Backend.intrinsic.institution ≅ Backend.lambdaSSA.institution :=
  Backend.intrinsic.iso.symm.trans Backend.lambdaSSA.iso

end Silmaril.MLIRSSA
