module

public import Silmaril.Prelude.ValueFamily.Algebra.Defs
public import Silmaril.Prelude.ValueFamily.Metadata

/-! Cardinality and explicit concatenation of dense positional subsets. -/

@[expose] public section
namespace Silmaril.ValueFamily.Pair

variable {A B : Type _} (F : A) (G : B) [Family.{_,0,0} F] [Family.{_,0,0} G]

instance (priority := low - 1) [f : FiniteTags F] [g : FiniteTags G] : FiniteTags (Pair F G) :=
  ⟨by obtain ⟨x⟩ := f.finite; obtain ⟨y⟩ := g.finite; exact ⟨inferInstance⟩⟩

instance (priority := low - 1) [f : Cardinality F] [g : Cardinality G] : Cardinality (Pair F G) where
  count := f.count + g.count
  exact_count := by
    obtain ⟨x, hx⟩ := f.exact_count; obtain ⟨y, hy⟩ := g.exact_count
    exact ⟨inferInstance, congr (congrArg Nat.add hx) hy⟩

section
variable [Positions F] [Positions G] [f : Positional F] [g : Positional G]

def index? : Tag (Pair F G) → Option (Fin (f.count + g.count))
  | .inl t => (f.index? t).map (Fin.castAdd g.count)
  | .inr t => (g.index? t).map (Fin.natAdd f.count)

/-- Opt in to concatenating just the positional fields, leaving all others unnumbered. -/
abbrev positions : Positions (Pair F G) := ⟨fun t => (index? F G t).map Fin.val⟩

attribute [local instance] positions

@[instance_reducible] def positional : @Positional _ (Pair F G) _ (positions F G) where
  count := f.count + g.count
  index? := index? F G
  fromFin := Fin.addCases (Sum.inl ∘ f.fromFin) (Sum.inr ∘ g.fromFin)
  position_eq _ := rfl
  index_from i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [index?, Positional.index_from]
  from_index t i h := by
    cases t <;> simp only [index?, Option.map_eq_some_iff] at h
    all_goals obtain ⟨j, hj, rfl⟩ := h; simp [Positional.from_index _ _ hj]

theorem position_left (t : Tag F) :
    (positions F G).position? (.inl t) = position? F t := by
  change ((f.index? t).map (Fin.castAdd g.count)).map Fin.val = _
  rw [f.position_eq, Option.map_map]; rfl

theorem position_right (t : Tag G) :
    (positions F G).position? (.inr t) = (position? G t).map (f.count + ·) := by
  change ((g.index? t).map (Fin.natAdd f.count)).map Fin.val = _
  rw [g.position_eq, Option.map_map, Option.map_map]; rfl

end

/-- Canonical positional inputs reproduce the complete concatenated order. -/
theorem positions_inOrder [Ordered F] [Ordered G] :
    @Positions.InOrder _ (Pair F G) _ (positions F G) _ := by
  intro t; cases t <;> rfl

end Silmaril.ValueFamily.Pair
