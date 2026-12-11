module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Definition
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Binding

/-! # Varying-model certificates for numeric family definitions -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Frame World Scope bindingRhs)
variable {T : Core.TypeModel} {w v : Frame} {b : Surface.Binding Surface.Expr}
  {x : Surface.Name} {rhs : Surface.Expr} {scope : Scope}

theorem plain (eq : bindingRhs b = some (x, rhs)) (h : Adapter.Defines T w scope x.val rhs v) :
    Nonempty (Definition T scope x.val b rhs v w) :=
  Proofs.plain eq h

theorem qualified {z : World} {i : Adapter.Constrained.Site z}
    (eq : bindingRhs b = some (x, rhs)) (h : Adapter.Constrained.Defines T i scope x.val rhs v) :
    Nonempty (Definition T scope x.val b rhs v z.frame) :=
  Proofs.qualified eq h

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
