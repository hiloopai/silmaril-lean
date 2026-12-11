module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain

/-! # Joint meaning of a dependency-checked sequence -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Equation

open Core

variable {F : Fragment} {ok : Ref F 0 → Prop}
  {eq : F.SymbolEq} {imports goal : List (Ref F 0)} {ds : List (Equation ok)}

/-- Once the imports agree, the native equations hold exactly when
all their declared instances and the requested observations agree. -/
theorem holds_iff (h : check eq imports ds goal) (base : ∀ r ∈ imports, ok r) :
    (∀ d ∈ ds, d.holds) ↔ (∀ d ∈ ds, ok d.lhs) ∧ ∀ r ∈ goal, ok r :=
  Proofs.holds_iff h base

/-- Supply the leaf obligations for a checked assertion or expression. -/
theorem discharge (h : check eq imports ds goal) (base : ∀ r ∈ imports, ok r)
    (laws : ∀ d ∈ ds, d.holds) : ∀ r ∈ goal, ok r :=
  ((holds_iff h base).mp laws).2

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Equation
