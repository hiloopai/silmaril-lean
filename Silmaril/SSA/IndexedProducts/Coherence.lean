module

public import Silmaril.SSA.IndexedProducts.Thms
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Enumerations, permutations and ordered flattening

These operations transport values. No interchange of effectful computations
is part of a change of enumeration.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {l m n : Nat} {I : Type v}

/-- An enumeration fixes the order, even for repeated field types. -/
def namedProd (e : Fin n ≃ I) (A : I → Type u) : (∀ i, A i) ≃ BProd (A ∘ e) :=
  (Equiv.piCongrLeft A e).symm.trans (prodEquiv _)

def namedSum (e : Fin n ≃ I) (A : I → Type u) : Sigma A ≃ BSum (A ∘ e) :=
  (Equiv.sigmaCongrLeft e).symm.trans (sumEquiv _)

variable (A : Fin n → Type u)

/-- Product projections pull back along a bijection. -/
def prodReindex (e : Fin m ≃ Fin n) : BProd A ≃ BProd (A ∘ e) :=
  (prodEquiv A).symm.trans (namedProd e A)

/-- Sum injections push forward along a bijection. -/
def sumReindex (e : Fin m ≃ Fin n) : BSum (A ∘ e) ≃ BSum A :=
  (namedSum e A).symm.trans (sumEquiv A)

@[simp] theorem project_reindex (e : Fin m ≃ Fin n) (i : Fin m) (x : BProd A) :
    project i (prodReindex A e x) = project (e i) x :=
  project_pack _ _

@[simp] theorem reindex_inject (e : Fin m ≃ Fin n) (i : Fin m) (x : A (e i)) :
    sumReindex A e (inject (A := A ∘ e) i x) = inject (e i) x :=
  congrArg (fun y : Variant (A ∘ e) => inject (A := A) (e y.1) y.2)
    ((sumEquiv (A ∘ e)).symm_apply_apply ⟨i, x⟩)

theorem prod_ext {x y : BProd A} (h : ∀ i, project i x = project i y) : x = y :=
  (prodEquiv A).symm.injective (funext h)

theorem sum_ext {R : Type v} {f g : BSum A → R}
    (h : ∀ i x, f (inject i x) = g (inject i x)) : f = g := by
  funext z
  obtain ⟨⟨i, x⟩, rfl⟩ := (sumEquiv A).surjective z
  exact h i x

theorem prodReindex_trans (e : Fin m ≃ Fin n) (f : Fin l ≃ Fin m) :
    (prodReindex A e).trans (prodReindex (A ∘ e) f) = prodReindex A (f.trans e) := by
  apply Equiv.ext fun x => prod_ext _ fun i => ?_
  simp only [Equiv.trans_apply, project_reindex]
  exact (project_reindex A (f.trans e) i x).symm

theorem sumReindex_trans (e : Fin m ≃ Fin n) (f : Fin l ≃ Fin m) :
    (sumReindex (A ∘ e) f).trans (sumReindex A e) = sumReindex A (f.trans e) := by
  apply Equiv.ext (congrFun (sum_ext _ fun i x => ?_))
  simp only [Equiv.trans_apply, reindex_inject]
  exact (reindex_inject A (f.trans e) i x).symm

section Rows

variable (k : Fin m → Nat) (B : Fin (∑ i, k i) → Type u)

/-- Row-major field types. Empty rows contribute no offsets. -/
abbrev row (i : Fin m) (j : Fin (k i)) : Type u := B (finSigmaFinEquiv ⟨i, j⟩)

/-- Group a flat product; the inverse flattens it. -/
def groupProd : BProd B ≃ BProd (fun i => BProd (row k B i)) :=
  (prodEquiv B).symm |>.trans (Equiv.piCongrLeft B finSigmaFinEquiv).symm
    |>.trans (Equiv.piCurry (row k B))
    |>.trans (Equiv.piCongrRight fun i => prodEquiv (row k B i))
    |>.trans (prodEquiv _)

/-- Flatten nested alternatives; the inverse recovers both tags. -/
def flattenSum : BSum (fun i => BSum (row k B i)) ≃ BSum B :=
  (sumEquiv _).symm |>.trans (Equiv.sigmaCongrRight fun i => (sumEquiv (row k B i)).symm)
    |>.trans (Equiv.sigmaAssoc (row k B)).symm
    |>.trans (Equiv.sigmaCongrLeft finSigmaFinEquiv)
    |>.trans (sumEquiv B)

theorem project_groupProd (x : BProd B) (i : Fin m) (j : Fin (k i)) :
    project j (project i (groupProd k B x)) = project (finSigmaFinEquiv ⟨i, j⟩) x := by
  change project j (project i (prodEquiv _ (fun a =>
    prodEquiv (row k B a) (fun b => project (finSigmaFinEquiv ⟨a, b⟩) x)))) = _
  rw [project_pack, project_pack]

theorem flattenSum_inject (i : Fin m) (j : Fin (k i)) (x : row k B i j) :
    flattenSum k B (inject i (inject j x)) = inject (finSigmaFinEquiv ⟨i, j⟩) x := by
  simp only [flattenSum, Equiv.trans_apply, inject, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply]
  rfl

variable (C : Fin (∑ i, k i) → Type v) (f : ∀ a, B a → C a)

theorem groupProd_natural (x : BProd B) :
    groupProd k C (prodMap f x) =
      prodMap (fun i => prodMap (fun j => f (finSigmaFinEquiv ⟨i, j⟩))) (groupProd k B x) := by
  apply prod_ext _ fun i => prod_ext _ fun j => ?_
  simp only [project_groupProd, project_map]

theorem flattenSum_natural :
    flattenSum k C ∘ sumMap (fun i => sumMap (fun j => f (finSigmaFinEquiv ⟨i, j⟩))) =
      sumMap f ∘ flattenSum k B := by
  refine sum_ext _ fun i => congrFun (sum_ext (row k B i) fun j x => ?_)
  simp only [Function.comp_apply, flattenSum_inject, map_inject]

end Rows
end Silmaril.SSA.IndexedProducts
