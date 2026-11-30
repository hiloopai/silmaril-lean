module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

/-! # Numeric scope checking for native ZFC formulas

Atoms require a context containing both indices. Binary connectives take the maximum
of the required contexts, and a binder discharges one variable from the body.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

private def scopeStep (child : Nat → Option Nat) (code : Nat) : Option Nat :=
  let tag := code % 32
  let payload := code / 32
  if tag = 1 then
    if payload = 0 then some 0 else none
  else if tag = 2 ∨ tag = 3 then
    some (max payload.unpair.1 payload.unpair.2 + 1)
  else if tag = 4 then
    child payload
  else if 5 ≤ tag ∧ tag ≤ 8 then
    let fields := payload.unpair
    (child fields.1).bind fun left => (child fields.2).map (max left)
  else if tag = 9 ∨ tag = 10 then
    (child payload).map Nat.pred
  else
    none

/-- The least scope size at which the raw numeric formula can be read. `none` denotes
malformed syntax. Recursion follows only smaller child codes. -/
def requiredScope (code : Nat) : Option Nat :=
  scopeStep (fun child => if _h : child < code then requiredScope child else none) code
termination_by code

/-- Check a raw formula without constructing a dependent formula. -/
def formulaWellScoped (scope code : Nat) : Bool :=
  (requiredScope code).any fun needed => decide (needed ≤ scope)

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
