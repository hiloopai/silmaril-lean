module

public import Silmaril.SSA.FiniteConsequence.Freyd
import Silmaril.Proofs.SSA.FiniteConsequence.Reach

/-! # Iteration checks the body on all reachable states together -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Arrow

open _root_.SSA.TypeModel

universe u
variable {D A B : Type u}

theorem reachable_empty (r : D × A → Set (B ⊕ A)) : reachable r ∅ = ∅ :=
  Silmaril.Proofs.SSA.FiniteConsequence.reachable_empty r

theorem reachable_union (r : D × A → Set (B ⊕ A)) (X Y : Set (D × A)) :
    reachable r (X ∪ Y) = reachable r X ∪ reachable r Y :=
  Silmaril.Proofs.SSA.FiniteConsequence.reachable_union r X Y

/-- Finite runs determine returns. Smallness checks one set containing
all finite prefixes, which can be infinite even from a singleton. -/
def iter (f : Arrow (D × A) (B ⊕ A)) : Arrow (D × A) B where
  ret := Rel.iter f.ret
  small X := f.small (reachable f.ret X)
  empty := by rw [reachable_empty]; exact f.empty
  union _ _ := by rw [reachable_union, f.union]

end Silmaril.SSA.FiniteConsequence.Arrow
