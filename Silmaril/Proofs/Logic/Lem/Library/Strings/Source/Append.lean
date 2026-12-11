module

public import Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs

/-! # The fold emitted for List.(++) inside the parsed String.stringAppend -/

namespace Silmaril.Logic.Lem.Library.Strings.Source.Proofs
open Shallow
set_option maxRecDepth 40000

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private abbrev State := List UInt8 × (List UInt8 → List UInt8 → List UInt8)

private def fold (xs : List UInt8) : State :=
  xs.foldr (fun c (p : State) => (c :: p.1, fun _ ys => c :: p.2 p.1 ys))
    ([], fun _ ys => ys)

private theorem append_fold (s r : List UInt8) :
    append t on s r = (fold s).2 s r := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem fold_eq (s r x : List UInt8) : (fold s).2 x r = s ++ r := by
  induction s generalizing x with
  | nil => rfl
  | cons c s ih => exact congrArg (List.cons c) (ih (fold s).1)

public theorem append_eq (s r : List UInt8) : append t on s r = s ++ r :=
  (append_fold t on s r).trans (fold_eq s r s)

end Silmaril.Logic.Lem.Library.Strings.Source.Proofs
