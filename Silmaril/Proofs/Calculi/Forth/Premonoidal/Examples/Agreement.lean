module

public import Silmaril.Calculi.Forth.Premonoidal.Examples.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Examples.Proofs
open Typed Concrete CategoryTheory
open scoped PremonoidalCategory

theorem duplicate_models : Models Typed.Examples.machine (handler duplicate) := by
  rintro p i o ⟨e, ⟨t, rfl⟩, s, rfl, rfl⟩ xs
  change Stack _ (t :: s) at xs
  rw [← Data.cons_pop xs]
  rfl

open EffectOrder in
theorem different : tick true ⋉ tick false ≠ tick true ⋊ tick false := by
  intro h
  have q := congrArg (fun f => (f.of (Data.empty, Data.empty) 0).2) h
  change 2 = 1 at q
  cases q

end Silmaril.Calculi.Forth.Premonoidal.Examples.Proofs
