module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Relational computations with an ideal of input sets

A new extension of Neel Krishnaswami's `ssa-v2` relational model,
`lean/SSA/Model/Rel.lean`. See `NOTICES/KrishnaswamiSSA`.
A computation records both possible returns and a predicate on sets
of inputs. Finite unions are small exactly when both parts are small.
-/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence

open _root_.SSA.TypeModel

universe u
variable {D A B C : Type u}

/-- The small sets form an ideal, possibly the whole powerset. -/
structure Arrow (D A : Type u) where
  ret : D → Set A
  small : Set D → Prop
  empty : small ∅
  union (X Y : Set D) : small (X ∪ Y) ↔ small X ∧ small Y

namespace Arrow

theorem ext {f g : Arrow D A} (h : f.ret = g.ret) (s : ∀ X, f.small X ↔ g.small X) : f = g := by
  have := funext (fun X => propext (s X))
  cases f; cases g; cases h; cases this; rfl

def pure (f : D → A) : Arrow D A where
  ret := Rel.pure f
  small _ := True
  empty := trivial
  union _ _ := by simp

def reidx (u : C → D) (f : Arrow D A) : Arrow C A where
  ret x := f.ret (u x)
  small X := f.small (u '' X)
  empty := by rw [Set.image_empty]; exact f.empty
  union _ _ := by rw [Set.image_union, f.union]

/-- All the environments in which the second computation can run. -/
def graph (r : D → Set A) (X : Set D) : Set (D × A) :=
  {p | p.1 ∈ X ∧ p.2 ∈ r p.1}

theorem graph_empty (r : D → Set A) : graph r ∅ = ∅ := by ext; simp [graph]

theorem graph_union (r : D → Set A) (X Y : Set D) :
    graph r (X ∪ Y) = graph r X ∪ graph r Y := by ext; simp [graph, or_and_right]

def bind (f : Arrow D A) (g : Arrow (D × A) B) : Arrow D B where
  ret := Rel.bind f.ret g.ret
  small X := f.small X ∧ g.small (graph f.ret X)
  empty := ⟨f.empty, by rw [graph_empty]; exact g.empty⟩
  union _ _ := by rw [graph_union, f.union, g.union]; tauto

def left (p : D × A) : D × (A ⊕ B) := (p.1, .inl p.2)
def right (p : D × B) : D × (A ⊕ B) := (p.1, .inr p.2)

def case (f : Arrow (D × A) C) (g : Arrow (D × B) C) : Arrow (D × (A ⊕ B)) C where
  ret := Rel.case f.ret g.ret
  small X := f.small (left ⁻¹' X) ∧ g.small (right ⁻¹' X)
  empty := ⟨f.empty, g.empty⟩
  union _ _ := by rw [Set.preimage_union, Set.preimage_union, f.union, g.union]; tauto

/-- Reachable states include initial states and all finite prefixes,
even on a path with no return. -/
inductive Visits (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) (d : D) : A → Prop
  | start {a} : (d, a) ∈ X → Visits r X d a
  | more {a a'} : Visits r X d a → Sum.inr a' ∈ r (d, a) → Visits r X d a'

def reachable (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) : Set (D × A) :=
  {p | Visits r X p.1 p.2}

end Arrow
end Silmaril.SSA.FiniteConsequence
