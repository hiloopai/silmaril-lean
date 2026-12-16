module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Swap
public import Silmaril.SSA.VectorTypicality.Examples.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open VectorTypicality (cells two)
open Chains

-- Zero exclusions suffice. Use just the two example definitions,
-- without importing their equation in the extended table.
private theorem uniform_two (m n : ℕ) (b : Bool) (φ : Fx) :
    Uniform (.arr X ((if b then cells n m else cells m n).hidden 2) φ)
      (realize (model N) (two m n b)) .emp := by
  refine ⟨0, ?_⟩
  rintro γ _ rfl
  refine ⟨∅, le_rfl, fun x _ u hx => ⟨∅, le_rfl, fun y _ w hy => ?_⟩⟩
  rw [join_func hx (join_emp _)] at hy
  simp only [Model.val] at hy
  have ne : y ≠ x := by simpa using (Heap.join_iff.mp hy).1
  change w ∈ ((if b then cells n m else cells m n).hidden 2).sat
    (γ, (model N).val (Γ := [X, X]) (if b then .var .z else .var (.s .z)) ((γ, x), y))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Model.val, Model.var]
    refine ⟨[x, y], ⟨rfl, by simp [ne.symm], ?_⟩, y, rfl, join_comm hy⟩
    rw [supp_punit]
    exact Finset.disjoint_empty_right _
  · simp only [↓reduceIte, Model.val, Model.var]
    refine ⟨[y, x], ⟨rfl, by simp [ne], ?_⟩, x, rfl, hy⟩
    rw [supp_punit]
    exact Finset.disjoint_empty_right _

theorem two_cells (m n : ℕ) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr X ((cells m n).hidden 2) φ)
      (realize (model N) (two m n false)) (realize (model N) (two n m true)) .emp) := by
  let v : V [] := .pop (S := sig) (.num m) .unit
  let z : V [] := .pop (S := sig) (.num n) .unit
  let t : Reg sig [X, X] (.arr X) := .app .stoup (.var (.s .z))
  exact (swap_iff (N := N) v z (t := t) (.ret _)).mpr
    ⟨uniform_two m n false φ, uniform_two n m true φ⟩

end SSA.TypedCompleteness.Exchange.Proofs
