module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Classes

/-! # Isolated MLIR versus the provable fragments of λ_lab, tree SSA and flat SSA -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational.Form

open Silmaril.MLIR.Institution (Model Equation)
open CategoryTheory Silmaril.Logic.Institution

variable (b : Form) {S T : Vocabulary}

structure Sentence (S : Vocabulary) where
  inputs : Nat
  outputs : Nat
  context : Fin inputs → S.Ty
  results : Fin outputs → S.Ty
  lhs : b.Normal S context results
  rhs : b.Normal S context results

noncomputable def sentences (S : Vocabulary) : Equation S ≃ b.Sentence S where
  toFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks e.lhs, b.blocks e.rhs⟩
  invFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks.symm e.lhs, b.blocks.symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk _ _ e.context e.results)
    (b.blocks.symm_apply_apply _) (b.blocks.symm_apply_apply _)
  right_inv e := congrArg₂ (Sentence.mk _ _ e.context e.results)
    (b.blocks.apply_symm_apply _) (b.blocks.apply_symm_apply _)

/-- Equality of Krishnaswami's native denotations. No inverse MLIR translation is used. -/
def Holds (M : Model S) (e : b.Sentence S) : Prop :=
  observe M (b.meaning e.lhs).val = observe M (b.meaning e.rhs).val

theorem satisfaction (M : Model S) (e : Equation S) : b.Holds M (b.sentences S e) ↔ e.Holds M := by
  change observe M (b.meaning (b.blocks e.lhs)).val = observe M (b.meaning (b.blocks e.rhs)).val ↔ _
  rw [meaning_blocks, meaning_blocks]
  exact agree M e

def room (S : Vocabulary) : Room.{0,1,1} where
  Sen := b.Sentence S
  Mod := Cat.of (Discrete (Packed S))
  Sat M := b.Holds M.as.unpack

noncomputable def comparison (S : Vocabulary) :
    Silmaril.MLIR.Institution.institution.obj S ≅ b.room S :=
  Silmaril.SSA.IndexedProducts.roomIso (b.sentences S) (Packed.iso S)
    (fun M e => b.satisfaction M.as.unpack e)

noncomputable def institution : Vocabulary ⥤ Room.{0,1,1} where
  obj := b.room
  map {S T} f := (b.comparison S).inv ≫ Silmaril.MLIR.Institution.institution.map f ≫ (b.comparison T).hom
  map_id _ := by simp
  map_comp _ _ := by simp [Category.assoc]

noncomputable def iso : Silmaril.MLIR.Institution.institution (withRegions := true) ≅ b.institution :=
  NatIso.ofComponents b.comparison (fun f => by
    change _ ≫ _ = _ ≫ (b.comparison _).inv ≫ _ ≫ _
    exact ((b.comparison _).hom_inv_id_assoc _).symm)

noncomputable def institutions :
    (show CoIns from ⟨_, Silmaril.MLIR.Institution.institution (withRegions := true)⟩) ≅
      (show CoIns from ⟨_, b.institution⟩) :=
  Silmaril.SSA.IndexedProducts.coInsIso b.iso

/-- Compare provable region classes directly with the intrinsic or extrinsic
finite-exit institutions, including normalized indexed expression packets. -/
noncomputable def toNative (c : Presentation) : b.institution ≅ c.institution :=
  b.iso.symm ≪≫ c.iso

noncomputable def compare (c : Form) : b.institution ≅ c.institution :=
  b.iso.symm ≪≫ c.iso

theorem reduct (f : S ⟶ T) : (b.institution.map f).mod =
    Discrete.functor (fun M : Packed T => Discrete.mk (M.reduct f)) :=
  (Presentation.binary .intrinsic).reduct f

theorem rename_sentence (f : S ⟶ T) (e : b.Sentence S) :
    equation ((b.sentences T).symm ((b.institution.map f).sen e)) =
      (equation ((b.sentences S).symm e)).map (rename f) := by
  change equation ((b.sentences T).symm ((b.sentences T) (((b.sentences S).symm e).map f))) = _
  rw [Equiv.symm_apply_apply]
  exact (equation_map f _).symm

end SSA.Indexed.MLIR.Regions.Relational.Form
