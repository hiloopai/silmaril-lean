module

public import Silmaril.Prelude.Definedness.Defs

/-! # Heterogeneous freeze: the operation and its laws

`Freeze Src Dst` is only an operation `Src → Dst`. Both types are inputs: one source may be
frozen into several legitimate targets (the same type, a type without undefined values, …), so
`Dst` is not an `outParam`.

The laws are separate propositions, assumed only where a result needs them:

* `SafeInclusion ι`: an inclusion `ι : Dst → Src` lands in the defined stratum;
* `PreservesDefined ι`: a defined value comes back unchanged through `ι` after freezing;
* `ResultDefined`: every frozen value is defined in `Dst`;
* `FreezesUndefTo c`: the chosen marker freezes to the specified value `c`;
  `FreezesUndefinedBy choice`: every undefined value `s` freezes to `choice s`.

Monotonicity is not a law of this file: it depends on the orders in use, so it is stated in
`Thms` with Mathlib's `Monotone` and `MonotoneOn` for whichever orders are supplied.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- A freeze operation from `Src` to `Dst`. No law is part of the class. -/
class Freeze (Src : Type u) (Dst : Type v) where
  /-- Freeze a value: typically the identity on defined values and a choice on undefined ones. -/
  freeze : Src → Dst

export Freeze (freeze)

namespace Freeze

variable {Src : Type u} {Dst : Type v}

/-- The inclusion `ι` lands in the defined stratum of `Src`. -/
def SafeInclusion [HasDefinedness Src] (ι : Dst → Src) : Prop := ∀ d : Dst, IsDefined (ι d)

/-- Freezing a defined value and including the result back gives the value itself. -/
def PreservesDefined [F : Freeze Src Dst] [HasDefinedness Src] (ι : Dst → Src) : Prop :=
  ∀ s : Src, IsDefined s → ι (F.freeze s) = s

/-- Every frozen value is defined. -/
def ResultDefined [F : Freeze Src Dst] [HasDefinedness Dst] : Prop :=
  ∀ s : Src, IsDefined (F.freeze s)

/-- The chosen undefined marker freezes to `c`. -/
def FreezesUndefTo [F : Freeze Src Dst] [HasDefinedness Src] [HasUndef Src] (c : Dst) : Prop :=
  F.freeze undef = c

/-- Every undefined value `s` freezes to `choice s`. -/
def FreezesUndefinedBy [F : Freeze Src Dst] [HasDefinedness Src] (choice : Src → Dst) : Prop :=
  ∀ s : Src, IsUndefined s → F.freeze s = choice s

end Freeze

end Silmaril
