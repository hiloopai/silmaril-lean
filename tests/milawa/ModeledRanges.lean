module

import Silmaril.Logic.Milawa.Admission.Range.Thms
meta import Silmaril.Logic.Milawa.Admission.Range.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def left : Formula := .pequal (.var "X") (.var "X")
private def right : Formula := .pequal (.var "Y") (.var "Y")

private def entry : State :=
  ⟨{ arities := [("NOT", 1), ("IF", 3)], axioms := [left, right], theorems := [right, left],
     baseEval := true, induction := true }, [("NOT", .function ["X"] (.symbol "X"))]⟩

#guard decide (entry = (CheckedRange.empty entry).finish)
#guard !(decide (entry = { entry with context := { entry.context with theorems := [left, right] } }))
#guard !(decide (entry = { entry with context := { entry.context with axioms := [right, left] } }))
#guard !(decide (entry = { entry with context := { entry.context with arities := [("IF", 3), ("NOT", 1)] } }))
#guard !(decide (entry = { entry with context := { entry.context with baseEval := false } }))
#guard !(decide (entry = { entry with context := { entry.context with induction := false } }))
#guard !(decide (entry = { entry with definitions := [("NOT", .function ["X"] .nil)] }))

#print axioms CheckedRange.append
#print axioms CheckedRange.link_hasModel
