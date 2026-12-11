module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # Reject a well-typed change to the mixed constructor case -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
open scoped Shallow

private def changed := lem_files% ["basic_classes.lem" => "type ordering = LT | EQ | GT",
  "either.lem" => "open import Basic_classes
type either 'a 'b = Left of 'a | Right of 'b
let either_setElemCompare cmpa cmpb x y =
  match (x, y) with
    | (Left x', Left y') -> cmpa x' y'
    | (Right x', Right y') -> cmpb x' y'
    | (Left _, Right _) -> GT
    | (Right _, Left _) -> GT
  end"]

set_option maxRecDepth 65536
private def d := changed.standard .hol (by lem_rfl)
example : (inputs? d).map (fun L => (saved? L).isSome) = some false := by lem_rfl
example : (d.development.world.bodyAt key).map (·.scheme) = some sig := by lem_rfl

private def mixed := sumType (optionType (.arr .bool .bool)) .bool
example : readType 5 (typeFields mixed ++ ["tail"]) = some (mixed, ["tail"]) := by lem_rfl
example : (readType 5 ["sum", "bool"]).isNone := by lem_rfl
example : typeFields (.named ⟨["Other"], "either", 2, 0⟩ Datatype.Adapter.anchor
    (Core.args₂ .bool .bool)) = ["unsupported"] := by lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
