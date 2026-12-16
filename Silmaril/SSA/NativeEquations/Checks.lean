module

import Silmaril.SSA.NativeEquations.Thms

/-! # Checked examples on a signature with overlapping pure and effectful names -/

namespace SSA.NativeEquations.Words

open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

private abbrev a : Bool ⊕ Bool := .inr false
private abbrev b : Bool ⊕ Bool := .inr true
private abbrev p : Bool ⊕ Bool := .inl false

example : LexEquations.RegionEq (lexical [a, p, b] true) (lexical [a, b] true) :=
  lexical_reflection.mp (lexical_iff.mpr ⟨rfl, rfl⟩)

example : ¬ Rgn.Eqv (lexical [a, b] true) (lexical [b, a] true) := by
  rw [lexical_iff]
  decide

example : ¬ Complete.Eqv [] (region [a, p, b] true) (region [a, b] true) [U] := by
  rw [complete_iff]
  decide

example : ¬ AbortEquiv false .nil .nil (native [a] true) (native [a] false) U := by
  rw [repaired_iff]
  decide

example : ¬ ∃ v : SSA.Tm (sig Bool Bool) .pure [.unit] .unit, Eqv (calls [a, p]) v.up := by
  rw [pure_iff]
  decide

end SSA.NativeEquations.Words
