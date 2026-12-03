module

public import Silmaril.Prelude.PossibleString.Defs

@[expose] public section
namespace Silmaril.PossibleString

universe u

def compatible {α : Type u} (p q : Point α) : Prop :=
  ∀ n ⦃x y : α⦄, x ∈ p n → y ∈ q n → x = y

def rawUnion {α : Type u} (p q : Point α) : Point α := fun n => p n ∪ q n

structure DPoint (α : Type u) where
  point : Point α
  deterministic : Deterministic point
  finiteSupport : FiniteSupport point

def emptyDPoint (α : Type u) : DPoint α where
  point := empty
  deterministic := by
    intro n x hx y hy
    exact False.elim (by simp [empty] at hx)
  finiteSupport := by
    rw [FiniteSupport]
    simp [support, empty]

noncomputable def partialUnion {α : Type u} (p q : DPoint α) : Option (DPoint α) := by
  classical
  exact if h : compatible p.point q.point then
    some {
      point := rawUnion p.point q.point
      deterministic := by
        intro n x hx y hy
        change x ∈ ((p.point n) ∪ (q.point n)) at hx
        change y ∈ ((p.point n) ∪ (q.point n)) at hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact p.deterministic n hx hy
        · exact h n hx hy
        · exact (h n hy hx).symm
        · exact q.deterministic n hx hy
      finiteSupport := by
        apply Set.Finite.subset (p.finiteSupport.union q.finiteSupport)
        intro n hn
        change (rawUnion p.point q.point n).Nonempty at hn
        rcases hn with ⟨x, hx | hx⟩
        · exact Set.mem_union_left _ ⟨x, hx⟩
        · exact Set.mem_union_right _ ⟨x, hx⟩
    }
  else none

end Silmaril.PossibleString
