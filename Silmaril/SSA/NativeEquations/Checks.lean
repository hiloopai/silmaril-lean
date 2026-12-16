module

import Silmaril.SSA.NativeEquations.Thms

/-! # Checked examples of mixed calls and recursive decisions -/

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

namespace SSA.NativeEquations.Decisions

open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

private abbrev retryRight : Body Unit := .node () (.leaf false) (.leaf true)
private abbrev retryLeft : Body Unit := .node () (.leaf true) (.leaf false)

example : ¬ Rgn.Eqv (lexical retryLeft) (lexical retryRight) := by
  rw [inherited_iff]
  decide

example : ¬ Complete.Eqv [] (region retryLeft) (region retryRight) [U] := by
  rw [complete_iff]
  decide

example : ¬ AbortEquiv false .nil .nil (native retryLeft) (native retryRight) U := by
  rw [repaired_iff]
  decide

-- Neither body returns. Only the second performs a test between restarts.
example : ¬ Region.Paper.Eqv [] (region (E := Unit) (.leaf true))
    (region (.node () (.leaf true) (.leaf true))) [U] := by
  rw [paper_iff]
  decide

end SSA.NativeEquations.Decisions
