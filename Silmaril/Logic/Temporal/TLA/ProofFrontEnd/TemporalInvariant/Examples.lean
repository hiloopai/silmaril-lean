module

import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! Executable extraction checks on inline sources. The pinned BoundedQueue
tree, its lowering and the kernel certificate are checked in
`tests/semantics/tla-sequence-source/BoundedQueue.lean`. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Examples

open Silmaril.Logic.Temporal.TLA ProofFrontEnd.TemporalInvariant

private meta def header : String :=
  "---- MODULE Counter ----\nCONSTANT c\nVARIABLES x, y\nInit == x = c\nNext == x' = x /\\ y' = y\n" ++
  "Inv == x = c\nSpec ==\n  /\\ Init\n  /\\ [][Next]_<<x, y>>\n"

private meta def run (tree : String) : Except String Plan :=
  match Surface.Parser.parseModule (header ++ tree ++ "====\n") with
  | .error error => .error s!"parse: {reprStr error}"
  | .ok source => (extract source "T").mapError reprStr

private meta def complete : String :=
  "THEOREM T == Spec => []Inv\n<1>1. Init => Inv\n  BY DEF Init, Inv\n" ++
  "<1>2. Inv /\\ [Next]_<<x, y>> => Inv'\n  BY DEF Inv, Next\n<1>3. QED BY <1>1, <1>2 DEF Spec\n"

private meta def rejects (tree : String) (diagnostic : String) : Bool :=
  match run tree with
  | .error found => found.startsWith s!"Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Diagnostic.{diagnostic}"
  | .ok _ => false

-- A tuple subscript, `BY DEF` leaves and the appended units after the theorem.
#guard match run complete with
  | .ok plan => plan.unresolved = [] && plan.subscript == ["x", "y"] && plan.live == 0 &&
      plan.theoremUnit == 6 && plan.initial.unit == 7 && plan.preserve.unit == 8
  | .error _ => false

#guard match run (complete.replace "  BY DEF Inv, Next\n" "  PROOF OMITTED\n") with
  | .ok plan => plan.unresolved = ["2"]
  | .error _ => false

#guard match run (complete.replace "  BY DEF Init, Inv\n" "") with
  | .ok plan => plan.unresolved = ["1"] && plan.initial.leaf == .missing
  | .error _ => false

-- A permuted subscript is a different observation tuple.
#guard rejects (complete.replace "[Next]_<<x, y>> => Inv'" "[Next]_<<y, x>> => Inv'") "subscriptMismatch"
#guard rejects (complete.replace "[Next]_<<x, y>> => Inv'" "[Next]_x => Inv'") "subscriptMismatch"
#guard rejects (complete.replace "<1>1. Init => Inv" "<1>1. Next => Inv") "initialMismatch"
#guard rejects (complete.replace "<1>3. QED BY <1>1, <1>2 DEF Spec" "<1>3. QED BY <1>2 DEF Spec")
  "qedCitation"
#guard rejects (complete.replace "Spec => []Inv" "Spec => Inv") "statementShape"
#guard rejects (complete.replace "Spec => []Inv" "Init => []Inv") "specShape"
#guard rejects (complete.replace "Spec => []Inv" "Live => []Inv") "specNotDefined"
-- The kernel decomposition reads `Spec` as a junction list; an infix `/\` is outside it.
#guard rejects (complete.replace "THEOREM T" "Spec2 == Init /\\ [][Next]_<<x, y>>\nTHEOREM T"
  |>.replace "Spec => []Inv" "Spec2 => []Inv" |>.replace "DEF Spec" "DEF Spec2") "specShape"

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Examples
