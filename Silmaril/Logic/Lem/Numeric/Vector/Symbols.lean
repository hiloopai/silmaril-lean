module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Numeric.Vector.Defs

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector

/-- Compare the parameters before identifying the dependent schemes.
In particular, two projections from the same vector may differ. -/
def compare : {s t : Core.Scheme} → (x : Sym s) → (y : Sym t) → Option (PLift (HEq x y))
  | _, _, .bitLit b, .bitLit c => if h : b = c then some ⟨by cases h; rfl⟩ else none
  | _, _, .empty, .empty => some ⟨.refl _⟩
  | _, _, .cons w, .cons v => if h : w = v then some ⟨by cases h; rfl⟩ else none
  | _, _, .get w i, .get v j =>
    if h : w = v ∧ i.val = j.val then some ⟨by cases h.1; cases Fin.ext h.2; rfl⟩ else none
  | _, _, .sub w i k _, .sub v j l _ =>
    if h : w = v ∧ i = j ∧ k = l then some ⟨by obtain ⟨rfl, rfl, rfl⟩ := h; rfl⟩ else none
  | _, _, _, _ => none

def symbolEq : fragment.SymbolEq := fun _ x y => (compare x y).map fun p => ⟨eq_of_heq p.down⟩

theorem symbolEq_iff {s} (x y : Sym s) : (symbolEq s x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((symbolEq s x y).get h).down
  · rintro rfl; cases x <;> simp [symbolEq, compare]

end Silmaril.Logic.Lem.Numeric.Vector
