module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Defs

/-! # Categorical refutations in the carried-register example

This reuses #8415's tables `loR`, `hiR` and `opR`, and its order `lo ≤ hi`.

- `allInl`: the store `p = a = inl ()`. There `hiR` asks `hi((inl (), inl ()))`
  first, while `loR` asks `lo((inl (), inl ()))`.
- `splitStore`: the store `p = inl ()`, `a = inr ()`. There the wrong-operand
  table `opR` asks `lo((inr (), inl ()))` first, while `hiR` asks
  `hi((inl (), inr ()))`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

/-- `p = a = inl ()`. -/
abbrev allInl : Reg → Value (ULift.{1} (RAtom Unit QR)) := fun _ => .inl .unit

/-- `p = inl ()`, `a = inr ()`. -/
abbrev splitStore : Reg → Value (ULift.{1} (RAtom Unit QR)) := upd (fun _ => .inl .unit) (N 7) (.inr .unit)

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
