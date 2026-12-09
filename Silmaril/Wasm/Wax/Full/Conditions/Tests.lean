module

public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
meta import Silmaril.Wasm.Wax.Full.Conditions.Bounded

/-! Regression tests for the exact bounded configuration search. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Tests

private def v (name : String) : Cond := .var (.noLoc name)
private def boolVars (n : Nat) : Vars :=
  (List.range n).map fun i => (s!"a{i}", { kind := .bool })
private def boolConds (n : Nat) : List Cond :=
  (List.range n).map fun i => v s!"a{i}"
private def conjunction (n : Nat) : Cond := .and (boolConds n)
private def hardCond : Cond := .cmp .eq (conjunction 3) (.or (boolConds 3))

private def stringVars : Vars :=
  [("target", { kind := .string, strings := ["wasi".toUTF8.toList, "web".toUTF8.toList] })]
private def stringConds : List Cond :=
  [.cmp .eq (.var (.noLoc "target")) (.string (.noLoc "wasi".toUTF8.toList)),
   .cmp .ne (.string (.noLoc "web".toUTF8.toList)) (.var (.noLoc "target"))]

private def versionVars : Vars :=
  [("v", { kind := .version, versions := [(1, 0, 0), (2, 0, 0)] })]
private def versionConds : List Cond :=
  [.cmp .lt (.var (.noLoc "v")) (.version 2 0 0),
   .cmp .gt (.version 1 0 0) (.var (.noLoc "v"))]

private def duplicateVars : Vars :=
  [("p", { kind := .bool }), ("p", { kind := .bool })]

private def smallVars : Vars :=
  [("p", { kind := .bool }), ("q", { kind := .bool })]

private def mixedConds : List Cond :=
  [v "p", .not (v "q"), .cmp .eq (v "p") (v "q"), .and [v "p", v "q"],
   .or [v "p", v "q"]]

-- The fallback agrees with exhaustive ordered representative selection on mixed
-- positive, negative, equality, and overlapping guards.
#guard match prunedConfigurations smallVars mixedConds,
    configurations smallVars mixedConds with
  | .ok a, .ok b => a == b
  | _, _ => false


#guard match prunedConfigurations smallVars [v "p", v "q"] with
  | .ok cs => cs == [[("p", .bool false), ("q", .bool false)],
      [("p", .bool true), ("q", .bool false)],
      [("p", .bool false), ("q", .bool true)],
      [("p", .bool true), ("q", .bool true)]]
  | _ => false

-- The first representative keeps the existing mixed-radix order.
#guard match boundedConfigurations smallVars [v "p"] with
  | .ok (ρ :: _) => decide (ρ = [("p", .bool false), ("q", .bool false)])
  | _ => false

-- A conjunction over nineteen booleans has two exact outcome vectors even though
-- its full region product exceeds the old enumeration budget.
#guard match boundedConfigurations (boolVars 19) [conjunction 19] with
  | .ok cs => cs.length == 2
  | _ => false
#guard match boundedConfigurations (boolVars 19) [conjunction 19] with
  | .ok [first, second] =>
      first == ((boolVars 19).map fun (x, _) => (x, Region.bool false)) &&
      second == ((boolVars 19).map fun (x, _) => (x, Region.bool true))
  | _ => false
#guard match configurations (boolVars 19) [conjunction 19] with
  | .error (.budget n) => n == 524288
  | _ => false

-- Independent guards still hit the distinct-outcome resource cap.
#guard match boundedConfigurations (boolVars 13) (boolConds 13) with
  | .error (.cap n) => n == 4097
  | _ => false

-- A smaller cap remains an explicit failure, never an approximated success.
#guard match boundedConfigurations smallVars [v "p"] 0 with
  | .error (.cap n) => n == 1
  | _ => false

-- A product whose guard remains unknown until each leaf still fails explicitly
-- when the pruned search budget is exhausted.
#guard match boundedConfigurations (boolVars 3) [hardCond] 4096 4 with
  | .error (.budget n) => n == 8
  | _ => false

-- Duplicate names are routed through the old enumerator because lookup and
-- mixed-radix assignments no longer describe a single binding.
private def sameConfigs (a b : Except Exit (List Config)) : Bool :=
  match a, b with
  | .ok a, .ok b => a == b
  | .error (.budget a), .error (.budget b) => a == b
  | .error (.cap a), .error (.cap b) => a == b
  | _, _ => false

#guard sameConfigs (prunedConfigurations duplicateVars [v "p"])
    (configurations duplicateVars [v "p"])

-- String and version literal orientations keep every distinct region in the
-- same order as exhaustive enumeration.
#guard sameConfigs (prunedConfigurations stringVars stringConds)
    (configurations stringVars stringConds)
#guard sameConfigs (prunedConfigurations versionVars versionConds)
    (configurations versionVars versionConds)

-- On complete configurations, partial evaluation agrees with the exact
-- evaluator for both value-condition families.
#guard match configurations stringVars stringConds, configurations versionVars versionConds with
  | .ok ss, .ok vs =>
      ss.all fun ρ => stringConds.all fun c => evalPartial ρ c == .known (eval stringVars ρ c) &&
      vs.all fun ρ => versionConds.all fun c => evalPartial ρ c == .known (eval versionVars ρ c)
  | _, _ => false

#guard match configurations stringVars stringConds, configurations versionVars versionConds with
  | .ok ss, .ok vs =>
      (ss.all fun ρ => stringConds.all fun c =>
        evalPartial ρ c == evalPartial (ρ ++ [("unused", .bool true)]) c) &&
      (vs.all fun ρ => versionConds.all fun c =>
        evalPartial ρ c == evalPartial (ρ ++ [("unused", .bool true)]) c)
  | _, _ => false

end Silmaril.Wasm.Wax.Full.Conditions.Tests
