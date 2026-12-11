module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare
open Core Datatype Library.Structural.Maybe
open Comparison (V O comp cond ord assign)
open scoped Core
variable {w : Elaboration.World} (L : Inputs w) (T : Order.Inputs w) (a b : Ty 0)

theorem ground (z : Saved L T) (ok : w.rules.isSome) (f : V w a → V w b → O w)
    (x : Option (V w a)) (y : Option (V w b)) :
    maybeAt L T z a b f (packAt L a x) (packAt L b y) = compareOption (token T) f x y :=
  Proofs.ground L T a b z ok f x y

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare
