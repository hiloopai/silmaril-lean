module

import all tests.lem.positive.Reading
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A declined installation cannot hide later test jobs -/

namespace Silmaril.Logic.Lem.Tests.Positive.Boundary
open Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 32768

def src := lem_files% [
  "use.lem" => "import Lib let b = Lib.b",
  "lib.lem" => "type t = | Tag let b = true"]

def linked (isa : Bool) := src.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

/-- Remove the installation callback from the reader, leaving the linked history intact. -/
def observe (isa : Bool) (file : String) : Option (Bool × Nat × List Nat × List (String × Bool)) := do
  let d := linked isa
  let (focus, others) := sites file (Guarded.expressions d.prepared) d.development.files rfl rfl
  let x ← focus
  return (x.complete, x.matched, x.declines.map (·.jobIndex), others)

theorem independent (isa : Bool) :
    observe isa "use.lem" = some (true, 1, [], [("lib.lem", false)]) := by
  cases isa <;> decide +kernel

theorem later (isa : Bool) :
    observe isa "lib.lem" = some (false, 1, [0], [("use.lem", true)]) := by
  cases isa <;> decide +kernel

end Silmaril.Logic.Lem.Tests.Positive.Boundary
