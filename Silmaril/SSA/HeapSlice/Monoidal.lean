module

public import Silmaril.SSA.HeapSlice.Tensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Coherence of the separating tensor

New proofs of Neel Krishnaswami's *ssa-v2*, `notes/heap-monad.md`
§§2.2, 2.4–5. The structural maps carry the original values and only
rearrange their join witnesses. Cancellation is unnecessary.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

/-- Monoid laws for a split. No cancellation or exact support law is needed. -/
structure Split.Monoid {A W : Type} [Nominal A W] (R : Split A W) where
  emp : W
  fixed (π : FinPerm A) : π • emp = emp
  unit (h : W) : R.rel h emp h
  comm {a b c} : R.rel a b c → R.rel b a c
  assoc {a b c ab abc} : R.rel a b ab → R.rel ab c abc → ∃ bc, R.rel b c bc ∧ R.rel a bc abc

abbrev laws (A W : Type) [NomSepAlg A W] : (separation A W).Monoid :=
  ⟨SepAlg.emp, NomSepAlg.smul_emp, SepAlg.join_emp, SepAlg.join_comm, SepAlg.join_assoc⟩

namespace Split.Monoid

variable {A W : Type} [Nominal A W] {R : Split A W} (M : R.Monoid)
  (X Y Z : Family A W)

/-- Place a nominal set entirely above the unit footprint. -/
@[implicit_reducible] def pure (B : Type) [Nominal A B] : Family A W where
  carrier := B
  fp _ := M.emp
  fp_smul π _ := (M.fixed π).symm

@[implicit_reducible] def I : Family A W :=
  letI := Nominal.discrete A Unit
  M.pure Unit

def swap : Hom (R.tensor X Y) (R.tensor Y X) where
  toFun p := ⟨p.snd, p.fst, p.fp, M.comm p.join⟩
  map_smul _ _ := rfl
  map_fp _ := rfl

def braid : R.tensor X Y ≅ R.tensor Y X where
  hom := M.swap X Y
  inv := M.swap Y X
  hom_inv_id := rfl
  inv_hom_id := rfl

def rightUnitor : R.tensor X M.I ≅ X where
  hom := ⟨Pair.fst, fun _ _ => rfl, fun p => R.unique (M.unit _) p.join⟩
  inv := ⟨fun x => ⟨x, (), X.fp x, M.unit _⟩, fun _ _ => Pair.ext rfl rfl, fun _ => rfl⟩
  hom_inv_id := Hom.ext fun _ => Pair.ext rfl rfl
  inv_hom_id := rfl

def leftUnitor : R.tensor M.I X ≅ X := M.braid M.I X ≪≫ M.rightUnitor X

/-- The new intermediate footprint is uniquely determined by the last two entries. -/
noncomputable def reassoc : Hom (R.tensor (R.tensor X Y) Z) (R.tensor X (R.tensor Y Z)) where
  toFun p :=
    let h := M.assoc p.fst.join p.join
    ⟨p.fst.fst, ⟨p.fst.snd, p.snd, h.choose, h.choose_spec.1⟩, p.fp, h.choose_spec.2⟩
  map_smul _ _ := Pair.ext rfl (Pair.ext rfl rfl)
  map_fp _ := rfl

noncomputable def associator : R.tensor (R.tensor X Y) Z ≅ R.tensor X (R.tensor Y Z) where
  hom := M.reassoc X Y Z
  inv := (M.swap X (R.tensor Y Z)).comp ((M.reassoc Y Z X).comp
    ((M.swap Y (R.tensor Z X)).comp ((M.reassoc Z X Y).comp (M.swap Z (R.tensor X Y)))))
  hom_inv_id := Hom.ext fun _ => Pair.ext (Pair.ext rfl rfl) rfl
  inv_hom_id := Hom.ext fun _ => Pair.ext rfl (Pair.ext rfl rfl)

/-- Naturality, pentagon and triangle reduce to equality on entries. -/
@[instance_reducible] noncomputable def monoidal : MonoidalCategory (Family A W) where
  tensorObj := R.tensor
  whiskerLeft X {_ _} f := R.map (Hom.id X) f
  whiskerRight f Y := R.map f (Hom.id Y)
  tensorHom := R.map
  tensorUnit := M.I
  associator := M.associator
  leftUnitor := M.leftUnitor
  rightUnitor := M.rightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := Hom.ext fun _ => Pair.ext rfl (Pair.ext rfl rfl)
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := Hom.ext fun _ => Pair.ext rfl (Pair.ext rfl (Pair.ext rfl rfl))
  triangle _ _ := Hom.ext fun _ => Pair.ext rfl rfl

/-- Both hexagons and involutivity of the braiding. -/
@[instance_reducible] noncomputable def symmetric :
    @SymmetricCategory (Family A W) _ M.monoidal := by
  letI := M.monoidal
  exact {
    braiding := M.braid
    braiding_naturality_right _ {_ _} _ := rfl
    braiding_naturality_left _ _ := rfl
    hexagon_forward _ _ _ := Hom.ext fun _ => Pair.ext rfl (Pair.ext rfl rfl)
    hexagon_reverse _ _ _ := Hom.ext fun _ => Pair.ext (Pair.ext rfl rfl) rfl
    symmetry _ _ := rfl }

end Split.Monoid

variable (A W : Type) [NomSepAlg A W]

abbrev unit := (laws A W).I
abbrev pure (B : Type) [Nominal A B] := (laws A W).pure B

noncomputable instance monoidal : MonoidalCategory (Family A W) := (laws A W).monoidal
noncomputable instance symmetric : SymmetricCategory (Family A W) := (laws A W).symmetric

end Silmaril.SSA.HeapSlice
