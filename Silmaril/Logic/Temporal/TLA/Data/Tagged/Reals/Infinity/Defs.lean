module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Defs

/-! # The designated `Infinity` and its stipulated order with the reals

*Specifying Systems* Fig. 18.5b defines `Infinity == CHOOSE x : x \notin Real`
and `MinusInfinity == CHOOSE x : x \notin Real \cup {Infinity}`. Its
`a \leq b` is a CASE with four arms: the field order on two reals,
`Infinity \leq b` is FALSE for `b` in `Real \cup {MinusInfinity}`,
`a \leq Infinity` is TRUE for `a` in `Real \cup {MinusInfinity}`, and
`a = b` gives TRUE. No arm compares `MinusInfinity` with a real.

`Value.infinity` is one admissible choice of `Infinity`: the empty payload
under its own `infinity` kind. No real, boolean, set, function (so no string,
tuple or record) and no character has this kind. `extendedLe` interprets the
first, the `Infinity`-against-real and the reflexive arms. The arms that
mention `MinusInfinity` are not interpreted, since this profile designates no
`MinusInfinity`; those operand pairs keep the fixed policy, as does every
other pair outside the CASE.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Value

/-- The designated ProtoReals `Infinity`. -/
def infinity : Value.{u} := tagged .infinity ∅

/-- ProtoReals `a \leq b` with the stipulated arms for `Infinity` against a
real (Fig. 18.5b). Every other operand pair is `realLe`: the field order on
two reals, `TRUE` on equal operands and the fixed policy otherwise. -/
noncomputable def extendedLe (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  open Classical in
  if x = infinity ∧ y.asReal.isSome then boolean false
  else if x.asReal.isSome ∧ y = infinity then boolean true
  else realLe policy x y

/-- Naturals `a < b == (a \leq b) /\ (a # b)` over `extendedLe`. -/
noncomputable def extendedLt (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  ofProp ((extendedLe policy x y).isTrue ∧ x ≠ y)

end Value

namespace ProtoReals

/-- The `CHOOSE` conditions of Fig. 18.5b on candidate `Infinity` and
`MinusInfinity` values: neither is a real, and they differ. -/
structure Infinities (inf minf : Value.{u}) : Prop where
  infinity_not_real : inf.asReal = none
  minus_not_real : minf.asReal = none
  minus_ne : minf ≠ inf

/-- The four arms of the Fig. 18.5b CASE for `a \leq b`, for chosen
`Infinity` and `MinusInfinity` values. Overlapping arms agree, so the CASE
fixes one value wherever some arm applies. -/
structure LeArms (le : Value.{u} → Value.{u} → Value.{u}) (inf minf : Value.{u}) : Prop where
  real : ∀ a b : ℝ, le (Value.real a) (Value.real b) = Value.ofProp (a ≤ b)
  infinity_le : ∀ y, y.asReal.isSome ∨ y = minf → le inf y = Value.boolean false
  le_infinity : ∀ x, x.asReal.isSome ∨ x = minf → le x inf = Value.boolean true
  refl : ∀ x, le x x = Value.boolean true

/-- The condition of the pinned `Reals.tla` body
`Infinity == CHOOSE i : (i \notin Real) /\ (\A r \in Real : i > r)`, read with
the reference `Real` instead of the dummy `"Reals"`, and with `i > r` as the
Naturals `r < i` of Fig. 18.6. -/
def PinnedInfinity (lt : Value.{u} → Value.{u} → Value.{u}) (i : Value.{u}) : Prop :=
  ¬ SetData.reals.mem i ∧ ∀ r : ℝ, lt (Value.real r) i = Value.boolean true

end ProtoReals

end Silmaril.Logic.Temporal.TLA.Data.Tagged
