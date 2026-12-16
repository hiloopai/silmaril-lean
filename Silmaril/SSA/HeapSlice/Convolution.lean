module

public import Silmaril.SSA.HeapSlice.DependentProduct
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The dependent product formula for the magic wand

New proof of the conjecture in Neel Krishnaswami's *ssa-v2*,
`notes/heap-monad.md` §2.5, natural in the result family.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace Split

variable {A W : Type} [Nominal A W] (R : Split A W)

/-- The graph of the partial operation. For heaps these are precisely
the disjoint pairs, with their uniquely determined union. -/
abbrev D := R.Pair (base A W) (base A W)

def left : nominalSet A R.D ⟶ nominalSet A W := ⟨Pair.fst, fun _ _ => rfl, fun _ => rfl⟩
def right : nominalSet A R.D ⟶ nominalSet A W := ⟨Pair.snd, fun _ _ => rfl, fun _ => rfl⟩
def merge : nominalSet A R.D ⟶ nominalSet A W := ⟨Pair.fp, fun _ _ => rfl, fun _ => rfl⟩

variable {X Y : Family A W}

def pieces (p : R.tensor X Y) : R.D := ⟨X.fp p.fst, Y.fp p.snd, p.fp, p.join⟩

abbrev grid (X Y : Family A W) := product (BaseChange.pull R.left X) (BaseChange.pull R.right Y)

theorem grid_left (p : R.grid X Y) : X.fp p.fst.snd = p.fp.fst :=
  (BaseChange.agrees R.left p.fst).trans (congrArg R.left p.join.1)

theorem grid_right (p : R.grid X Y) : Y.fp p.snd.snd = p.fp.snd :=
  (BaseChange.agrees R.right p.snd).trans (congrArg R.right p.join.2)

variable (X Y)

def attach : R.tensor X Y ⟶ BaseChange.push R.merge (R.grid X Y) where
  toFun p := ⟨BaseChange.mk R.left (R.pieces p) p.fst rfl, BaseChange.mk R.right (R.pieces p) p.snd rfl,
    R.pieces p, rfl, rfl⟩
  map_smul π p := by
    have h : R.pieces (π • p) = π • R.pieces p := Pair.ext (X.fp_smul π _) (Y.fp_smul π _)
    exact Pair.ext (Pair.ext h rfl) (Pair.ext h rfl)
  map_fp _ := rfl

def detach : BaseChange.push R.merge (R.grid X Y) ⟶ R.tensor X Y where
  toFun p := ⟨p.fst.snd, p.snd.snd, p.fp.fp, by erw [grid_left, grid_right]; exact p.fp.join⟩
  map_smul _ _ := Pair.ext rfl rfl
  map_fp _ := rfl

/-- Tensor is the dependent sum of the product of the two pullbacks. -/
def tensorIso : R.tensor X Y ≅ BaseChange.push R.merge (R.grid X Y) where
  hom := R.attach X Y
  inv := R.detach X Y
  hom_inv_id := rfl
  inv_hom_id := Hom.ext fun p => by
    have h : R.pieces (R.detach X Y p) = p.fp := Pair.ext (R.grid_left p) (R.grid_right p)
    exact Pair.ext (Pair.ext (h.trans p.join.1.symm) rfl) (Pair.ext (h.trans p.join.2.symm) rfl)

open BaseChange

def convolution (X : Family A W) : Family A W ⥤ Family A W :=
  reindex R.left ⋙ (diagonal A R.D).times (pull R.right X) ⋙ sigma R.merge

def convolutionIso (X : Family A W) : R.convolution X ≅ R.times X :=
  NatIso.ofComponents (fun Z => (R.tensorIso Z X).symm) (fun _ => Hom.ext fun _ => Pair.ext rfl rfl)

/-- The dependent composite Π₁ (π₂* X ⇒ m* Y), functorial in Y. -/
def dependentHom (X : Family A W) : Family A W ⥤ Family A W :=
  reindex R.merge ⋙ (diagonal A R.D).internalHom (pull R.right X) ⋙ pi R.left

def dependentAdjunction : R.convolution X ⊣ R.dependentHom X :=
  (prodAdjunction R.left).comp (((diagonal A R.D).adjunction (pull R.right X)).comp
    (BaseChange.adjunction R.merge))

/-- Uniqueness of the right adjoint identifies the two function spaces. -/
def dependentHomIso : R.internalHom X ≅ R.dependentHom X :=
  (R.adjunction X).rightAdjointUniq ((R.dependentAdjunction X).ofNatIsoLeft (R.convolutionIso X))

def wandIso : R.wand X Y ≅ prod R.left (exponential (pull R.right X) (pull R.merge Y)) :=
  (R.dependentHomIso X).app Y

end Split
end Silmaril.SSA.HeapSlice
