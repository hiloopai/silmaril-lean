module

public import Silmaril.SSA.HeapSlice.Over

/-! # Dependent sum and pullback of nominal families (§2.5) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace BaseChange

variable {A B W : Type} [Nominal A B] [Nominal A W] (f : nominalSet A B ⟶ nominalSet A W)

/-- Compose the footprint with the base map. -/
@[implicit_reducible] def push (X : Family A B) : Family A W where
  carrier := X
  nominal := X.nominal
  fp x := f (X.fp x)
  fp_smul π x := (congrArg f (X.fp_smul π x)).trans (Hom.map_smul f π _)

@[implicit_reducible] def sigma : Family A B ⥤ Family A W where
  obj := push f
  map g := ⟨g, Hom.map_smul g, fun x => congrArg f (Hom.map_fp g x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A base point and an element above its image. -/
@[implicit_reducible] def pull (Y : Family A W) : Family A B where
  carrier := product (push f (base A B)) Y
  nominal := (product _ _).nominal
  fp := Split.Pair.fst
  fp_smul _ _ := rfl

def mk {Y : Family A W} (b : B) (y : Y) (e : Y.fp y = f b) : pull f Y :=
  ⟨b, y, f b, rfl, e⟩

theorem agrees {Y : Family A W} (x : pull f Y) : Y.fp x.snd = f x.fst :=
  x.join.2.trans x.join.1.symm

@[implicit_reducible] def reindex : Family A W ⥤ Family A B where
  obj := pull f
  map g := ⟨fun p => mk f p.fst (g p.snd) ((Hom.map_fp g _).trans (agrees f p)),
    fun π p => Split.Pair.ext rfl (Hom.map_smul g π p.snd), fun _ => rfl⟩
  map_id _ := Hom.ext fun _ => Split.Pair.ext rfl rfl
  map_comp _ _ := rfl

def bijection (X : Family A B) (Y : Family A W) : (push f X ⟶ Y) ≃ (X ⟶ pull f Y) where
  toFun g := ⟨fun x => mk f (X.fp x) (g x) (Hom.map_fp g x),
    fun π x => Split.Pair.ext (X.fp_smul π x) (Hom.map_smul g π x), fun _ => rfl⟩
  invFun k := ⟨fun x => (k x).snd, fun π x => congrArg Split.Pair.snd (Hom.map_smul k π x),
    fun x => (agrees f (k x)).trans (congrArg f (Hom.map_fp k x))⟩
  left_inv _ := rfl
  right_inv k := Hom.ext fun x => Split.Pair.ext (Hom.map_fp k x).symm rfl

def adjunction : sigma f ⊣ reindex f :=
  Adjunction.mkOfHomEquiv {
    homEquiv := bijection f
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ := rfl }

end BaseChange
end Silmaril.SSA.HeapSlice
