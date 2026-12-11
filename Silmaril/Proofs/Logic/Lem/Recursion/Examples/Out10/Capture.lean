module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Substitution

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs

theorem capture {w : Elaboration.World} {z : Symbols w} {x y : Name w.types}
    (c : Captures z x y) : ¬ PreservesFree z := by
  rintro ⟨free, var, lam, step⟩
  obtain ⟨ne, value, eq⟩ := c
  have src := (lam x y (variableOf z x)).mpr ⟨ne, (var x x).mpr rfl⟩
  have arg := (lam y x (variableOf z y)).mpr ⟨ne.symm, (var y y).mpr rfl⟩
  have result := step _ _ x y value src arg
  rw [eq] at result
  exact ((lam y y _).mp result).1 rfl

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
