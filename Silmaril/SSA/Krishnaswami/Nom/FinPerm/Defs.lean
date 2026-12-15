module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image
import Silmaril.Proofs.SSA.Krishnaswami.Nom.FinPerm.Subgroup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/FinPerm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Finite permutations of names (heap-monad.md 1.1)

`FinPerm 𝔸` is the group of permutations of `𝔸` that move only finitely many names.  These
are the permutations of `heap-monad.md` 1.1 and of `lab-assertions.md` 5.1.
-/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*}

/-- The permutations that move finitely many names, as a subgroup. -/
def finPerm (𝔸 : Type*) : Subgroup (Perm 𝔸) where
  carrier := {π | {a | π a ≠ a}.Finite}
  one_mem' := by simp
  mul_mem' := by exact proof_finite_mul
  inv_mem' := by exact proof_finite_inv

/-- A permutation of names that moves finitely many of them. -/
def FinPerm (𝔸 : Type*) : Type _ := ↥(finPerm 𝔸)

namespace FinPerm

instance : Group (FinPerm 𝔸) := inferInstanceAs (Group ↥(finPerm 𝔸))

/-- The underlying permutation. -/
def toPerm (π : FinPerm 𝔸) : Perm 𝔸 := Subtype.val (p := (· ∈ finPerm 𝔸)) π

instance : CoeFun (FinPerm 𝔸) fun _ => 𝔸 → 𝔸 := ⟨fun π => π.toPerm⟩

theorem ext {π σ : FinPerm 𝔸} (h : ∀ a, π a = σ a) : π = σ :=
  Subtype.ext (Equiv.ext h)

/-- A finite permutation moves finitely many names. -/
theorem finite_moved (π : FinPerm 𝔸) : {a | π a ≠ a}.Finite := π.2

@[simp] theorem mul_apply (π σ : FinPerm 𝔸) (a : 𝔸) : (π * σ) a = π (σ a) := rfl

@[simp] theorem one_apply (a : 𝔸) : (1 : FinPerm 𝔸) a = a := rfl

@[simp] theorem inv_apply_self (π : FinPerm 𝔸) (a : 𝔸) : π⁻¹ (π a) = a :=
  π.toPerm.symm_apply_apply a

@[simp] theorem apply_inv_self (π : FinPerm 𝔸) (a : 𝔸) : π (π⁻¹ a) = a :=
  π.toPerm.apply_symm_apply a

theorem injective (π : FinPerm 𝔸) : Function.Injective π := π.toPerm.injective

/-- A finite permutation as an embedding, for the image of a finite set. -/
def toEmbedding (π : FinPerm 𝔸) : 𝔸 ↪ 𝔸 := π.toPerm.toEmbedding

@[simp] theorem toEmbedding_apply (π : FinPerm 𝔸) (a : 𝔸) : π.toEmbedding a = π a := rfl

theorem mem_map {π : FinPerm 𝔸} {B : Finset 𝔸} {a : 𝔸} :
    a ∈ B.map π.toEmbedding ↔ π⁻¹ a ∈ B :=
  Finset.mem_map_equiv (f := π.toPerm)

theorem map_inv_map (π : FinPerm 𝔸) (B : Finset 𝔸) :
    (B.map π⁻¹.toEmbedding).map π.toEmbedding = B := by
  ext a
  rw [mem_map, mem_map, inv_inv, apply_inv_self]

/-- The image by `π` and then by its inverse. -/
theorem map_map_inv (π : FinPerm 𝔸) (B : Finset 𝔸) :
    (B.map π.toEmbedding).map π⁻¹.toEmbedding = B := by
  have := map_inv_map π⁻¹ B
  rwa [inv_inv] at this

/-- The inverse of a permutation that fixes a name fixes it. -/
theorem inv_apply_of_fixes {π : FinPerm 𝔸} {a : 𝔸} (h : π a = a) : π⁻¹ a = a := by
  conv_lhs => rw [← h]
  exact inv_apply_self π a

variable [DecidableEq 𝔸]

/-- The exchange of two names. -/
def swap (a b : 𝔸) : FinPerm 𝔸 :=
  ⟨Equiv.swap a b, by exact proof_finite_swap a b⟩

end FinPerm

end SSA.Nom
