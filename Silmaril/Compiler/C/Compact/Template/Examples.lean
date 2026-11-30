module

public import Silmaril.Compiler.C.Compact.Template.Codec

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Template

open Silmaril.Compiler.C

/-- Read the argument twice. The statement hole falls through directly. -/
def copyArgument : Filling := [.expr .i32 1 (.slot 0), .stmt 2 .skip]

/-- Each expression occurrence computes a comparison. The statement hole can
inspect the newly initialized local, and returns early if it is zero. -/
def testArgument : Filling :=
  [.expr .i32 1 (.bin .gt (.slot 0) (.literal 1)),
    .stmt 2 (.branch (.slot 1) .skip (.ret (.literal 9)))]

/-- Inspect a checked template with a signed-int entry, keeping the final slot array
visible and reporting a static rejection separately from a dynamic stop. -/
def Program.inspect (program : Program) (filling : Filling) (entry : Entry) :
    Except String (Except Stop (Flow.Control Int × Entry)) := do
  let body ← program.instantiate filling
  unless program.admitsEntry entry do throw "invalid signed-int template entry"
  return body.run flowSemantics entry

end Silmaril.Compiler.C.Compact.Template
