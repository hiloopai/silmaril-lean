module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Numeric.Link.Family

/-! # Comparing family symbols without forgetting phantom sizes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Scheme
variable {n k : Nat} (s : Scheme n k)

def instanceEq : {a b : Core.Scheme} → (x : s.Instance a) → (y : s.Instance b) → Option (PLift (HEq x y))
  | _, _, .mk ν _, .mk μ _ =>
    if h : ∀ i, ν i = μ i then some ⟨by cases funext h; rfl⟩ else none

def symbolEq : s.fragment.SymbolEq := fun _ x y => (s.instanceEq x y).map fun p => ⟨eq_of_heq p.down⟩

theorem symbolEq_iff {a : Core.Scheme} (x y : s.Instance a) : (s.symbolEq a x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((s.symbolEq a x y).get h).down
  · rintro rfl; cases x; simp [symbolEq, instanceEq]

end Silmaril.Logic.Lem.Numeric.Scheme
