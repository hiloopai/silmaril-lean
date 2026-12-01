module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Example

/-! # Hidden empty slots separate native and ambient equality

In `hiddenCtx`, the name `()` reaches an atom and the newest slot is anonymous
and empty. Every model admitted by `NamedValid` sees that slot, so `inl ()` and
`inr ()` are valid there. Native repaired LetCase cannot use the slot and does
not relate them: their equations agree with those of the context that only has
the named atom, where the pending-request model separates the injections.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example

open LocallyNameless (AbortEquiv)
open scoped LetSeq.StraightLine.Structural

theorem hidden_empty_valid : NamedValid leftDerivation rightDerivation :=
  ExampleProofs.hidden_empty_valid

theorem hidden_empty_ambient : Ambient hiddenCtx .nil left right bit :=
  (namedValid_iff_ambient _ _).mp hidden_empty_valid

theorem hidden_empty_not_abortEquiv : ¬ AbortEquiv false hiddenCtx .nil left right bit :=
  ExampleProofs.hidden_empty_not_abortEquiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example
