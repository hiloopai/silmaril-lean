module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Thms

/-! # Mutation controls at the grammar file boundary -/

open Silmaril.Logic.Lem.Surface.Parser.Certificate Mly

private def nameRule : Alternative := ⟨"\n  ", " ", ["X"], "\n    ", " X_l($1, loc ()) "⟩

example : nameRule.valid = true := by decide +kernel

-- The same text can be partitioned dishonestly by assigning a symbol
-- to whitespace. Such a partition cannot justify an empty RHS.
private def hidden : Alternative := {nameRule with afterBar := " X", rhs := []}

example : nameRule.text = hidden.text ∧ hidden.valid = false := by decide +kernel
example : ({nameRule with rhs := ["X Y"]} : Alternative).valid = false := by decide +kernel
example : ({nameRule with action := "a } | X { b"} : Alternative).valid = false := by decide +kernel
example : ({nameRule with action := "a \"b"} : Alternative).valid = false := by decide +kernel
example : noSeparator "fake %% header".toList = false := by decide +kernel

example {ts w ds} (h : reconstruct ts w = some ds) : ¬ w.Uses 364 :=
  fun hu => by have := (file_rule h hu).1.2.2.2.2; omega
