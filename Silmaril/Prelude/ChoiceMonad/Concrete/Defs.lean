module

public import Silmaril.Prelude.NSet.Defs
public import Mathlib.Data.Set.Functor

/-! # The genuine nonempty-set monad -/

@[expose] public section

namespace Silmaril.NSet

universe u

variable {α β : Type u}

/-- Bind is the union of all continuation choices reachable from the input. -/
def bind (s : NSet α) (f : α → NSet β) : NSet β :=
  ⟨⋃ a ∈ (s : Set α), (f a : Set β), by
    rcases s.nonempty with ⟨a, ha⟩
    exact (f a).nonempty.mono <| Set.subset_iUnion_of_subset a <|
      Set.subset_iUnion_of_subset ha (Set.Subset.rfl)
  ⟩

instance : Monad NSet where
  pure := NSet.singleton
  bind := NSet.bind

end Silmaril.NSet

