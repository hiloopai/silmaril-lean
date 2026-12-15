module

public import Silmaril.SSA.IndexedProducts.Values
public import Silmaril.SSA.IndexedProducts.Split
import Silmaril.Proofs.SSA.IndexedProducts.Naturality

/-! # Computation, naturality and the universal properties of finite tuples and variants -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {n : Nat} {A : Fin n → Type u} {B : Fin n → Type v}

/-- A map respecting the binary operation commutes with expansion at every arity. -/
theorem fold_map {α : Type u} {β : Type v} (f : α → β)
    (z : α) (b : α → α → α) (c : β → β → β)
    (hb : ∀ a a', f (b a a') = c (f a) (f a')) (a : Fin n → α) :
    f (fold z b a) = fold (f z) c (f ∘ a) :=
  Silmaril.Proofs.SSA.IndexedProducts.fold_map f z b c hb a

theorem prodEquiv_natural (f : ∀ i, A i → B i) (x : Tuple A) :
    prodEquiv B (fun i => f i (x i)) = prodMap f (prodEquiv A x) :=
  Silmaril.Proofs.SSA.IndexedProducts.prodEquiv_natural f x

theorem sumEquiv_natural (f : ∀ i, A i → B i) (i : Fin n) (x : A i) :
    sumEquiv B ⟨i, f i x⟩ = sumMap f (sumEquiv A ⟨i, x⟩) :=
  Silmaril.Proofs.SSA.IndexedProducts.sumEquiv_natural f i x

theorem prodEquiv_step (C : Fin (n + 2) → Type u) (x : Tuple C) :
    prodEquiv C x = (x 0, prodEquiv (Fin.tail C) (Fin.tail x)) := rfl

theorem sumEquiv_zero (C : Fin (n + 2) → Type u) (x : C 0) :
    sumEquiv C ⟨0, x⟩ = Sum.inl x := rfl

theorem sumEquiv_succ (C : Fin (n + 2) → Type u) (i : Fin (n + 1)) (x : C i.succ) :
    sumEquiv C ⟨i.succ, x⟩ = Sum.inr (sumEquiv (Fin.tail C) ⟨i, x⟩) := rfl

def project (i : Fin n) (x : BProd A) : A i := (prodEquiv A).symm x i

def inject (i : Fin n) (x : A i) : BSum A := sumEquiv A ⟨i, x⟩

/-- Select exactly one branch. The codomain may itself be a computation type. -/
def casesOn {R : Type v} (f : ∀ i, A i → R) (x : BSum A) : R :=
  let y := (sumEquiv A).symm x
  f y.1 y.2

@[simp] theorem project_pack (x : Tuple A) (i : Fin n) :
    project i (prodEquiv A x) = x i :=
  congrFun ((prodEquiv A).symm_apply_apply x) i

@[simp] theorem pack_project (x : BProd A) : prodEquiv A (fun i => project i x) = x :=
  (prodEquiv A).apply_symm_apply x

@[simp] theorem casesOn_inject {R : Type v} (f : ∀ i, A i → R) (i : Fin n) (x : A i) :
    casesOn f (inject i x) = f i x :=
  congrArg (fun y : Variant A => f y.1 y.2) ((sumEquiv A).symm_apply_apply ⟨i, x⟩)

theorem casesOn_eta {R : Type v} (g : BSum A → R) :
    casesOn (fun i x => g (inject i x)) = g :=
  funext fun x => congrArg g ((sumEquiv A).apply_symm_apply x)

@[simp] theorem project_map (f : ∀ i, A i → B i) (x : BProd A) (i : Fin n) :
    project i (prodMap f x) = f i (project i x) := by
  obtain ⟨y, rfl⟩ := (prodEquiv A).surjective x
  rw [← prodEquiv_natural, project_pack, project_pack]

@[simp] theorem map_inject (f : ∀ i, A i → B i) (i : Fin n) (x : A i) :
    sumMap f (inject i x) = inject i (f i x) :=
  (sumEquiv_natural f i x).symm

end Silmaril.SSA.IndexedProducts
