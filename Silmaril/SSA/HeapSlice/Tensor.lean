module

public import Silmaril.SSA.HeapSlice.Defs

/-!
# Separating tensor over a nominal partial operation

Neel Krishnaswami, *ssa-v2*, `notes/heap-monad.md` §§2.2, 2.5.
The join witness records the composite footprint. Functionality ensures
it adds no information to a compatible pair. The heap API uses domain disjointness.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

/-- Graph of an equivariant partial binary operation. -/
structure Split (A W : Type) [Nominal A W] where
  rel : W → W → W → Prop
  unique {a b c d} : rel a b c → rel a b d → c = d
  rename (π : FinPerm A) {a b c} : rel a b c → rel (π • a) (π • b) (π • c)

/-- Use Krishnaswami's existing join relation, including on heaps. -/
abbrev separation (A W : Type) [NomSepAlg A W] : Split A W :=
  ⟨SepAlg.Join, SepAlg.join_func, NomSepAlg.join_smul⟩

namespace Split

variable {A W : Type} [Nominal A W] (R : Split A W) (X Y : Family A W)

/-- Two values with a compatible footprint. -/
structure Pair where
  fst : X
  snd : Y
  fp : W
  join : R.rel (X.fp fst) (Y.fp snd) fp

variable {R X Y}

@[ext] theorem Pair.ext {p q : R.Pair X Y} (h : p.fst = q.fst) (k : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h; cases k
  congr 1; exact R.unique ‹_› ‹_›

instance : SMul (FinPerm A) (R.Pair X Y) where
  smul π p := ⟨π • p.fst, π • p.snd, π • p.fp, by simpa using R.rename π p.join⟩

@[simp] theorem Pair.smul_fst (π : FinPerm A) (p : R.Pair X Y) :
    (π • p).fst = π • p.fst := rfl

@[simp] theorem Pair.smul_snd (π : FinPerm A) (p : R.Pair X Y) :
    (π • p).snd = π • p.snd := rfl

@[simp] theorem Pair.smul_fp (π : FinPerm A) (p : R.Pair X Y) :
    (π • p).fp = π • p.fp := rfl

instance : Nominal A (R.Pair X Y) where
  one_smul p := Pair.ext (one_smul _ _) (one_smul _ _)
  mul_smul π σ p := Pair.ext (mul_smul π σ _) (mul_smul π σ _)
  exists_supports p := by
    classical
    obtain ⟨s, h⟩ := Nominal.exists_supports (𝔸 := A) (p.fst, p.snd)
    exact ⟨s, fun π e => Pair.ext (congrArg Prod.fst (h π e)) (congrArg Prod.snd (h π e))⟩

variable (R X Y)

/-- Convolution on the graph of the partial operation. -/
@[implicit_reducible] def tensor : Family A W where
  carrier := R.Pair X Y
  fp := Pair.fp
  fp_smul _ _ := rfl

variable {X Y} {X' Y' : Family A W}

def map (f : Hom X X') (g : Hom Y Y') : Hom (R.tensor X Y) (R.tensor X' Y') where
  toFun p := ⟨f p.fst, g p.snd, p.fp, by simpa using p.join⟩
  map_smul π p := Pair.ext (f.map_smul π p.fst) (g.map_smul π p.snd)
  map_fp _ := rfl

end Split

variable {A W : Type} [NomSepAlg A W]

abbrev tensor (X Y : Family A W) := (separation A W).tensor X Y

abbrev tensorMap {X Y X' Y' : Family A W} (f : Hom X X') (g : Hom Y Y') :=
  (separation A W).map f g

section Heap

variable [DecidableEq A] {X Y : Obj A}

/-- The canonical tensor pair over the union of disjoint heap domains. -/
def pair (x : X) (y : Y) (h : Disjoint (X.fp x).dom (Y.fp y).dom) : tensor X Y :=
  ⟨x, y, Heap.union (X.fp x) (Y.fp y), h, rfl⟩

@[simp] theorem pair_fp (x : X) (y : Y) (h : Disjoint (X.fp x).dom (Y.fp y).dom) :
    (tensor X Y).fp (pair x y h) = Heap.union (X.fp x) (Y.fp y) := rfl

@[simp] theorem pair_eta (p : tensor X Y) : pair p.fst p.snd p.join.1 = p :=
  Split.Pair.ext rfl rfl

end Heap
end Silmaril.SSA.HeapSlice
