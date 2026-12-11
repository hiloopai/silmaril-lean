module

public import Silmaril.Logic.Lem.Recursion.Iteration.Thms

/-! # Observing a tail iteration in a join-semilattice -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
variable {α : Type} {D : Type*} [SemilatticeSup D]

/-- The observation need not be injective. No update law is required
when the original test succeeds. -/
structure Loop.Grows (L : Loop α) (v : α → D) (f : D → D) : Prop where
  test : ∀ x, L.stop x = true ↔ f (v x) ≤ v x
  update : ∀ x, L.stop x = false → v (L.next x) = f (v x) ⊔ v x

/-- The first coordinate is the initial observation. -/
def seeded (f : D →o D) : D × D →o D where
  toFun p := f p.2 ⊔ p.1
  monotone' _ _ h := sup_le_sup (f.monotone h.2) h.1

end Silmaril.Logic.Lem.Recursion.Iteration
