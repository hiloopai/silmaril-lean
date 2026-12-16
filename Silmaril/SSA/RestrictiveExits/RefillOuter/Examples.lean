module

import Silmaril.SSA.RestrictiveExits.RefillOuter.Thms

/-! Public response tests using the selected laws of Krishnaswami's original heap. -/

open SSA SSA.Ref SSA.Std SSA.HavocIndependence Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

example (n : Size) (a : Instruction) :
    Der (specs ℕ) (eff ℕ) (ax ℕ) withoutCreation
      (.eqReg true (exit n a) (program n a .both) (program n a .after) (entry n a)) ↔ n = .one :=
  outer_past_iff (fun _ => id) n a

example (A : Law → Prop)
    (d : Der (specs ℕ) (eff ℕ) (ax ℕ) A
      (.eqReg true (exit .one .choice) (program .one .choice .before)
        (program .one .choice .after) (entry .one .choice))) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy :=
  needs_creation (.inl rfl) d
