# TLA+ exact decimals, the Reals signature and real arithmetic

## Reference

*Specifying Systems* §16.1.11 predefines decimal literals:
`c₁⋯cₘ.d₁⋯dₙ` equals `c₁⋯cₘd₁⋯dₙ / 10ⁿ`, using the division of the
ProtoReals module. §18.4 requires `Nat ⊆ Int ⊆ Real`. Figure 18.5
defines `Real` as a complete ordered field containing the naturals, and
`a / b` as `CHOOSE c ∈ Real : a = b * c`. Figure 18.8 re-exports `Real`, `/`
and `Infinity` from ProtoReals in the Reals module. The arithmetic and order
operators of Naturals are the same ProtoReals operators on every real.
Figure 18.6 defines `+`, `-`, `*`, `^` and `\leq` as the ProtoReals operators,
`a \geq b` as `b \leq a`, `a < b` as `(a \leq b) /\ (a # b)` and `a > b` as
`b < a`. Figure 18.7 defines `-. a` as `0 - a`. In Fig. 18.5b, ProtoReals
`a + b` and `a * b` apply the chosen field's operations. `a - b` is the real `c`
with `c + b = a`, and `a \leq b` is a CASE whose first arm is the field order
on two reals. The other arms cover `Infinity`, `MinusInfinity` and `a = b`
([Infinity](#infinity)).
[Numbers, §16.1.11](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=326) ·
[Numbers modules, §18.4 and Figs. 18.5–18.8](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=362)

## Carrier

`Value.real : ℝ → Value` uses Mathlib's real field, not the rationals.
An integral real is the tagged integer itself. Every other real has a new
`real` kind whose payload is the set of codes of rationals below it (a
Dedekind cut). `Value.real_injective` proves that distinct reals have distinct
values. `Value.real_intCast` proves integer conservativity:
`real (n : ℝ) = integer n`. `asReal` decodes both integers and other
reals, and `asReal_integer` returns the cast integer. Booleans and sets
decode to `none`. `SetData.reals` is the image of `ℝ`, and
`integer_mem_reals` gives `Int ⊆ Real`.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Thms.lean)

`Decimal.value whole digits : ℚ` is
`(whole * 10ⁿ + digits) / 10ⁿ` with `n` the number of fractional digits, and
`Value.decimal` casts it into `ℝ`. No floating point is involved. Normalization:
`Decimal.value_append_zero` removes a trailing zero digit, and
`Value.decimal_zeros` proves that a decimal with only zero fractional digits
is the tagged integer of its whole part. Leading fractional zeroes are
significant. `Value.decimal_eq_div` states the §16.1.11 definition as real
division of the two integer numerals.

A separate `infinity` kind holds the designated `Value.infinity`
([Infinity](#infinity)); `asReal` and `asInt` decode it to `none`.

`Value.div` returns `real (a / b)` for real operands with `b ≠ 0`.
`div_integer_of_dvd` returns the tagged integer quotient when the divisor
divides the dividend. A zero divisor and non-real operands use the caller's
fixed `Unspecified` policy with the new `div` operation tag. For `0 / 0` the
reference choice is some real. The policy may return any value. For a nonzero
dividend no real witness exists.

## Source profile

`DataElab.RealSource.inputs` extends the attested integer signatures with a
projection of the pinned `Reals` module at
`bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`. Members 0, 1 and 2 are `Real`,
`/` and `Infinity` in source order, and the module `EXTENDS Integers`.
The interpretation table admits all three by full declaration identity.
`Infinity` is the designated `Value.infinity` ([Infinity](#infinity)).

`RealSource.lowerState` checks levels and lowers from the same registry. A
lowering hook turns each decimal literal with a nonempty ASCII-digit
fraction into the attested `/` applied to its numerator and denominator
numerals. `RealSource.eval_decimalTerm` proves that every admitted literal
evaluates to `Value.decimal whole digits` under any tagged policy and
valuation. The hook depends only on the attested identity, so a local
operator named `/` does not change decimal meaning. Other lowering profiles
reject decimal literals as before.
[Profile](../../../Silmaril/Logic/Temporal/TLA/DataElab/RealSource/Defs.lean) ·
[Profile laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/RealSource/Thms.lean) ·
[Pinned Reals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Reals.tla)

## Ordered-field operations

`Value.realAdd`, `realSub`, `realMul`, `realNeg`, `realLe` and `realLt`
decode both operands with `asReal` and compute in `ℝ`. An integral result is
again the tagged integer, because `Value.real` normalizes it. The operand pair
can be two integers, two non-integral reals or one of each. `realLt` is
`realLe` together with inequality, following Fig. 18.6.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/Data/Tagged/Reals.lean)

| Law | Statement |
| --- | --- |
| Denotation | `realAdd_real`, `realSub_real`, `realMul_real`, `realNeg_real`: `real a ∘ real b = real (a ∘ b)` for every `a b : ℝ`. `realLe_real` and `realLt_real` give `ofProp (a ≤ b)` and `ofProp (a < b)`. |
| Mixed operands | `realAdd_real_integer`, `realMul_integer_real`, `realLe_real_integer`, `realLt_integer_real` use the cast `(n : ℝ)` for the integer operand. |
| Integer conservativity | `realAdd_eq_add`, `realSub_eq_sub`, `realMul_eq_mul`, `realLe_eq_le`, `realLt_eq_lt`: the real operation equals the integer one unless both operands are reals and one is non-integral. `realNeg_eq_intNeg` has the unary form. `realAdd_integer` and its companions give the integer equations. |
| Non-real operands | `realAdd_bad_left`/`_right`, `realSub_bad_left`, `realMul_bad_right`, `realNeg_bad` and `realLe_bad_left` return the caller's policy on the original operands. They use the tags `.add`, `.sub`, `.mul`, `.intNeg` and `.le` of the integer operations. |
| Reflexive order | `realLe_self`: `x \leq x` is `TRUE` for every value. This is the reference `a = b` arm. |

The policy branch is the integer operations' branch. An operand that is not a
real gives the same policy call in both profiles. `realLe` and `realLt` have no
`Infinity` arms; the profile's order operators add them
([Infinity](#infinity)). The `-` arms for `Infinity` and `MinusInfinity` are
not modeled.

In `RealSource`, `lift` sends the pinned Naturals members `+`, `-` and `*`
and the Integers member `-.` to these operations, `<`, `>`, `\leq` and `\geq`
to the extended order of [Infinity](#infinity), and
the Naturals member `^` to `realPow` (next section) and the Naturals member `..`
to `realInterval` ([Ranges with real bounds](#ranges-with-real-bounds)). It
selects by full declaration identity. `Nat`, `Int`, `%` and `\div` keep their
integer primitives. `RealSource.operatorAt_of_integer` states this
table. `RealSource.external_conservative` applies at every attested Naturals and
Integers identity: on arguments that are each a tagged integer or outside
`Real`, none of them `Infinity`, the real profile's interpretation equals the
integer profile's, except for `^` at a nonzero base and a negative exponent
(next section).
`IntegerSource` is unchanged.
[Profile proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/DataElab/RealSource.lean)

## Integer powers of reals

### Reference audit

Fig. 18.6 defines Naturals `a ^ b` as the ProtoReals `^`, so it is not
restricted to natural exponents by the book. Fig. 18.5b defines `a ^ b` as
`exp[a, b]`, where `exp` is chosen from the functions on
`(RPos × Real) ∪ (Real × RPos) ∪ ((Real \ {0}) × Int)` satisfying

1. `f[r, 1] = r` for every real `r`,
2. `f[r, m + n] = f[r, m] * f[r, n]` for `r # 0` and integers `m`, `n`,
3. `f[0, r] = 0` for `r > 0`,
4. `f[r, s * t] = f[f[r, s], t]` for `r > 0` and reals `s`, `t`, and
5. `s ≤ t ⇒ f[r, s] ≤ f[r, t]` for `r, s, t > 0`.

Conjunct 5, as printed and as stated in the accompanying prose, holds only for
bases `r ≥ 1`. Conjuncts 1 and 2 give `f[1/2, 1] = 1/2` and
`f[1/2, 2] = 1/4`, so conjunct 5 would need `1/2 ≤ 1/4`.
`ProtoReals.not_powMonotone` proves this, using only points of the reference
domain. Read literally, the `CHOOSE` has no witness and the book fixes no value
of `a ^ b`, not even `2 ^ 3`.

The profile does not rely on conjunct 5. `ProtoReals.powAlgebra_rpow` shows
that conjuncts 1–4 hold for Mathlib's `Real.rpow`, so they are consistent.
`ProtoReals.natPow_of_one_add_zero` shows that conjuncts 1–3 alone determine
`f[a, n] = a ^ n` for every real `a` and natural `n` except `0 ^ 0`. Integer
powers already rely on this reading. `ProtoReals.intPow_of_one_add` shows that
conjuncts 1–2 alone determine `f[a, b] = a ^ b`, Mathlib's integer power, for
every nonzero real `a` and integer `b`. At `b = -n` this is `1 / a ^ n`, since
`f[a, n] * f[a, -n] = f[a, 0] = 1`. `ProtoReals.intPow_of_one_add_zero` and
`PowAlgebra.intPow` combine both into the slice `a # 0 ∨ b > 0`.
`ProtoReals.not_powDomain_zero` shows that `0 ^ b` with `b ≤ 0`, including
`0 ^ 0`, is outside the domain. These are consequences of the consistent
algebraic fragment, not agreement with the printed predicate, which fixes
nothing.
[Predicate](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Power/Defs.lean) ·
[Audit theorems](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Power/Thms.lean) ·
[Fig. 18.5b](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=365)

### Interpreted slice

`Value.realPow` returns `real (a ^ b)`, Mathlib's integer power (`zpow`), when
the base decodes as a real `a`, the exponent as an integer `b`, and `a ≠ 0` or
`b > 0`. Every other operand pair takes the integer `pow`'s policy branch with
the tag `.pow` and the original operands. These include `0 ^ 0`, `0 ^ b` for
negative `b`, non-integral exponents and non-real operands. An exponent written
`2.0` is the tagged integer `2`.

| Law | Statement |
| --- | --- |
| Denotation | `realPow_real_intCast`: `real a ^ integer b = real (a ^ b)` when `a ≠ 0 ∨ 0 < b`. `realPow_real_natCast` is the natural case and `realPow_real_neg_natCast` gives `real (a ^ n)⁻¹` at `-n` for `a ≠ 0`. `realPow_intCast_eq_rpow` and `realPow_eq_rpow` restate them with `Real.rpow`. |
| Reference agreement | `realPow_intCast_eq_of_one_add_zero` and `realPow_eq_of_powAlgebra`: the result is `f[a, b]` for every `f` satisfying conjuncts 1–3. `realPow_eq_of_one_add_zero` is the natural case. |
| Edge cases | `realPow_real_zero` (`a ^ 0 = 1` for `a ≠ 0`), `realPow_real_one`, `realPow_zero_natCast` (`0 ^ n = 0` for `n > 0`), `realPow_succ` (one step through `realMul`), `realPow_neg` (`a ^ (-b) = 1 / a ^ b` through `div`). |
| Integer coherence | `realPow_eq_pow`: equal to the integer `pow`, policy calls included, unless the base is a non-integral real or a nonzero base meets a negative exponent. `realPow_integer` gives the integer equation. `realPow_integer_neg` states the difference: `integer a ^ integer b` is `real (a ^ b)` for `a ≠ 0`, `b < 0`, where `pow` calls the policy. |
| Policy | `realPow_zero_zero`, `realPow_zero_neg`, `realPow_bad_left` and `realPow_bad_right` (non-integer exponent, including a non-integral real). |

`RealSource.external_conservative` covers `^` except at a nonzero base with a
negative exponent, which it now excludes by hypothesis. `external_pow_nonzero`
gives the real profile's value there, and `integer_external_pow_neg` shows
that the integer profile still calls the policy at every negative exponent.
`RealPrimitive.pow` has the specification `∀ a b, args = [real a, integer b] →
a ≠ 0 ∨ 0 < b → result = real (a ^ b)`. `IntegerSource` is unchanged.

## Ranges with real bounds

### Reference audit

| Source | What it says about `a .. b` |
| --- | --- |
| Book, Fig. 18.6 | `a .. b == {i ∈ R!Int : (a ≤ i) ∧ (i ≤ b)}`, with `≤` the ProtoReals `\leq`. Its first CASE arm is the field order when both sides are in `Real` (Fig. 18.5b), and `Int ⊆ Real`. So for real bounds the range is the set of integers between them, with no further choice. |
| Pinned `Naturals.tla` | The body is the dummy `{a, b}`; the module says every tool supplies its own implementation. Its comment states the same definition as the book, `{i \in Int : (a \leq i) /\ (i \leq b)}`. The gate checks this file's hash and resolves `..` to its member 11. |
| Pinned `Integers.tla`, `Reals.tla` | Neither redefines `..`. `Reals` adds `Real`, `/` and `Infinity` only. |
| Pinned TLC | `..` is the Java override `Integers.DotDot(IntValue, IntValue)` on 32-bit integers. TLC rejects every decimal literal ("TLC can't handle real numbers"), so it has no verdict on real bounds. A non-integer bound such as `TRUE .. 2` is an evaluation error. |

The sources agree: real bounds have one denotation, a set of integers rather
than an interval of reals. The profile interprets it. A non-real bound reaches
the `\leq` arms for `Infinity`, `MinusInfinity` and `a = b`, or no arm, so it
keeps the integer `.interval` policy, as do `Infinity` bounds, which are not
interpreted.
[Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla) ·
[Fig. 18.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=366) ·
[TLC override](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Integers.java)

### Interpreted range

`SetData.realRange a b` is the comprehension `{n ∈ Int : a ≤ n ∧ n ≤ b}` over
the tagged integers. `Value.realInterval` returns `set (realRange a b)` when
both bounds decode as reals, integral or not. Otherwise it takes the integer
`interval`'s policy branch, with the tag `.interval` and the original operands.

| Law | Statement |
| --- | --- |
| Comprehension | `SetData.mem_realRange`: the members are exactly the values `integer n` with `a ≤ n ≤ b` in `ℝ`. `integer_mem_realRange` is the integer form. `real_not_mem_realRange`: no non-integral real is a member. |
| Reference `\leq` | `Value.mem_realInterval_iff_realLe`: on real bounds `x`, `y`, the members are the `integer n` with `x \leq n` and `n \leq y` under the profile's own `realLe`. |
| Floor and ceiling | `realRange_eq_intRange`: `realRange a b = intRange ⌈a⌉ ⌊b⌋`. `realRange_eq_empty_iff`: the range is empty iff `⌊b⌋ < ⌈a⌉`, which can hold with `a ≤ b`. `realInterval_real_integer` and `realInterval_integer_real` give mixed bounds. |
| Integer coherence | `realRange_intCast`: integer bounds give `intRange`. `realInterval_eq_interval`: equal to the integer `interval`, policy calls included, unless both bounds are reals and one is non-integral. `realInterval_integer` gives the integer equation. `realInterval_not_integral_left` and `_right` state the difference: the real profile gives the set, and `interval` calls the policy. |
| Policy | `realInterval_bad_left` and `realInterval_bad_right`. |

`RealPrimitive.interval` has the specification `∀ a b, args = [real a, real b]
→ result = set (realRange a b)`. `external_conservative` covers `..` with no
new hypothesis, since its integral arguments give the integer interval.
`external_interval_real` gives the real profile's value at the attested `..`,
and `integer_external_interval_not_integral` shows that the integer profile
still calls the policy at a non-integral bound. `IntegerSource` is unchanged.

## Infinity

### Reference audit

| Source | What it says about `Infinity` |
| --- | --- |
| Book, Fig. 18.5b | `Infinity == CHOOSE x : x \notin Real` and `MinusInfinity == CHOOSE x : x \notin Real \cup {Infinity}`: arbitrary values outside `Real`. `a \leq b` is a CASE with the arms `(a \in Real) /\ (b \in Real) → field order`, `(a = Infinity) /\ (b \in Real \cup {MinusInfinity}) → FALSE`, `(a \in Real \cup {MinusInfinity}) /\ (b = Infinity) → TRUE` and `a = b → TRUE`. `a - b` has arms giving `MinusInfinity` for `r - Infinity` and `Infinity` for `r - MinusInfinity`. `+`, `*`, `/` and `^` have no `Infinity` case. |
| Book, §18.4 prose | `∀ r ∈ Real : −Infinity < r < Infinity` and `−(−Infinity) = Infinity`. `-Infinity` is `0 - Infinity`, so `MinusInfinity`. The printed CASE has no arm for `MinusInfinity` against a real, so it does not give `−Infinity < r`; only the arms that involve `Infinity` are stipulated. |
| Book, Figs. 18.6–18.8 | Naturals `<`, `>`, `\geq` are `(a \leq b) /\ (a # b)`, `b < a` and `b \leq a`. Reals re-exports `Real`, `/` and `Infinity`, not `MinusInfinity`. |
| Pinned `Reals.tla` | Member 2 is `Infinity == CHOOSE i : (i \notin Real) /\ (\A r \in Real : i > r)`, over the dummy `Real == "Reals"` and the dummy Naturals `>` (`a = b`). Read with the reference `Real` and `>`, it asks for a non-real above every real. There is no `MinusInfinity`. |
| Pinned TLC | No Java override. Every evaluation of `Infinity` runs the dummy body and fails: "TLC attempted to evaluate an unbounded CHOOSE", at line 17 of `Reals`. |

Both sources leave the identity of `Infinity` open beyond `Infinity ∉ Real`.
They agree on its order against reals and itself. The profile interprets
exactly that slice.
[Fig. 18.5b](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=365) ·
[§18.4](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=362) ·
[Pinned Reals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Reals.tla)

### Representation

`Value.infinity` is the empty payload under a new `infinity` kind. Any value
outside `Real` would meet the reference `CHOOSE`. A fresh kind keeps the choice
from coinciding with a value that already has a meaning: `real_ne_infinity`,
`integer_ne_infinity`, `boolean_ne_infinity`, `set_ne_infinity`,
`character_ne_infinity` and `function_ne_infinity` cover every constructor, so
`string_ne_infinity` rules out the string `"Infinity"` and any record or tuple.
`infinity_not_mem_reals` and `infinity_not_mem_integers` give `Infinity ∉ Real`
and `Infinity ∉ Int`. The `Unspecified` policy is a parameter and may itself
return `Value.infinity`. Every law holds for every policy, and no law states
that a policy result differs from `Infinity`. The profile admits `Infinity` by
its full declaration identity (Reals member 2), not by name.

The equalities `Infinity = "Infinity"` or `Infinity = {}` are `FALSE` in this
profile. The reference leaves them open, so these are choices of the profile.
The fixture does not parse string literals, because the real profile lowers the
core fragment only. The string case is the theorem `string_ne_infinity`.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Infinity/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Reals/Infinity/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/Data/Tagged/Reals/Infinity.lean)

### Extended order

`Value.extendedLe` is `FALSE` on `Infinity` against a real, `TRUE` on a real
against `Infinity`, and `realLe` otherwise. `extendedLt` is
`(extendedLe x y) ∧ x ≠ y`, following Fig. 18.6. `realLe`, `realLt` and their
laws are unchanged.

| Law | Statement |
| --- | --- |
| Finite pairs | `extendedLe_real`, `extendedLt_real`: the field order on two reals. `extendedLe_eq_realLe` and `extendedLt_eq_realLt`: off the `Infinity`-against-real pairs, the extended order is `realLe` and `realLt`. |
| Stipulated arms | `extendedLe_real_infinity` (`TRUE`), `extendedLe_infinity_real` (`FALSE`), `extendedLt_real_infinity` (`TRUE`), `extendedLt_infinity_real` (`FALSE`). |
| Self | `extendedLe_self` (`TRUE` for every value, the `a = b` arm) and `extendedLt_self` (`FALSE` for every value). |
| Integer coherence | `extendedLe_eq_le`, `extendedLt_eq_lt`: equal to the integer order, policy calls included, unless both operands are reals with a non-integral one or one is `Infinity` and the other a real. `extendedLe_integer`, `extendedLt_integer`. `le_integer_infinity` states the difference: the integer `\leq` calls the policy on `[integer n, infinity]`. |
| Policy | `extendedLe_bad`: unequal operands with a non-real member, other than `Infinity` against a real, keep `.le` on the original operands. This includes `Infinity` against any other non-real: the arms that would decide it name `MinusInfinity`, which is not designated. |
| Reference arms | `ProtoReals.LeArms le inf minf` states the four CASE arms and `ProtoReals.Infinities` the `CHOOSE` conditions. `LeArms.eq_extendedLe`: every `le` satisfying the arms with `inf = Value.infinity`, for any `minf`, equals `extendedLe` on `Real ∪ {Infinity}`. `leArms_extendedLe`: `extendedLe` satisfies all four arms for a candidate `minf` when the policy gives `[infinity, minf]` `FALSE` and `[minf, infinity]` `TRUE`; the profile fixes neither. `pinnedInfinity_infinity`: the pinned body's condition holds under `extendedLt`. |

`RealPrimitive.le`, `.lt`, `.ge` and `.gt` use `extendedOrder`, whose
specification adds the three `Infinity` cases to the field-order equation.
`RealPrimitive.infinity` is the constant `Value.infinity`.
`external_conservative` gains the hypothesis that no argument is `Infinity`.
`external_le_infinity` gives the profile's values at the attested `\leq`, and
`integer_external_le_infinity` shows that the integer profile still calls the
policy. `IntegerSource` is unchanged and does not resolve `Infinity`.

### Not interpreted

`MinusInfinity`, `-Infinity`, the `-` arms, `Infinity + r`, `Infinity / r`,
`^` and `..` with an `Infinity` bound keep their operations' policy calls on
the original operands. No rule is taken from an extended-real library.
`Infinity \leq v` for a non-real `v` other than `Infinity` keeps the policy,
since the reference decides it only when `v` is `MinusInfinity`.

### Fixture

The third gate resolves the pinned and projected registries, checks the
`Infinity` identity and the routing of the four order members, the resolver
uses, and constant level for all 27 definitions.
[Source fixture](../../../tests/semantics/tla-real-source/RealInfinity.tla) ·
[Lean gate](../../../tests/semantics/tla-real-source/RealInfinity.lean)

| Source | Checked result |
| --- | --- |
| `Infinity` | `Value.infinity` |
| `Infinity \in Real`, `Infinity \in Int`, `Infinity = 1.5`, `Infinity = 0` | `FALSE` |
| `Infinity = Infinity` | `TRUE` |
| `1.5 < Infinity`, `-2 \leq Infinity`, `Infinity > 0.25`, `Infinity \geq 7` | `TRUE` |
| `Infinity < 1.5`, `Infinity \leq -0.5`, `3 > Infinity`, `0.5 \geq Infinity` | `FALSE` |
| `Infinity \leq Infinity`, `Infinity \geq Infinity` / `Infinity < Infinity`, `Infinity > Infinity` | `TRUE` / `FALSE` |
| `0.5 < 1`, `2 \leq 3` | `TRUE`, unchanged |
| `Infinity \leq {}`, `TRUE \leq Infinity` | `.le` policy on the original operands |
| `Infinity + 1`, `-Infinity`, `1 - Infinity`, `1 .. Infinity`, `Infinity / 2` | `.add`, `.intNeg`, `.sub`, `.interval`, `.div` policy on the original operands |
| Local `Infinity == 5` beside `EXTENDS Integers` | `Infinity < 7` is `TRUE` and `10 < Infinity` is `FALSE`: the integer `5` |
| `Infinity` from a same-named `Reals` signature under a foreign ID | rejected by level checking, and by lowering at both call sites |
| `1 < Infinity` with `EXTENDS Integers` | resolution fails with `unknownName Infinity` |
| `1 \leq Infinity` at the integer profile's `\leq` | `.le` policy, against `TRUE` in the real profile (`parsed_integer_profile_order`) |

`ExactDecimals` now lowers `UsesInfinity` to the attested member and proves it
is `Value.infinity`. In `RealArithmetic`, `{} \leq 0.5` keeps its `.le` policy
result and `{} \leq {}` stays `TRUE` under the extended order.

With `--sany`, the pinned JavaCC parser accepts the fixture and SANY gives all
27 definitions constant level. With `--tlc`, `1 < Infinity` and
`Infinity \leq Infinity` both fail in TLC with the unbounded-`CHOOSE` error at
`Reals` line 17. TLC gives no verdict on `Infinity`, and none is claimed.

## Source gate

The gate downloads the pinned `Naturals`, `Integers` and `Reals` files and
checks their SHA-256 hashes. Three Lean gates check fixture modules against
these files. Each resolves the full source bytes and the
signature projection and compares unit indices, names, kinds, arities,
imports and export counts. It also checks the fixture's resolved uses of `/`,
`Real`, `Int`, `\div` and `Infinity`. All 15 fixture definitions have
constant level. The kernel checks equations on the lowered terms for every
tagged policy and valuation.
[Source fixture](../../../tests/semantics/tla-real-source/ExactDecimals.tla) ·
[Lean gate](../../../tests/semantics/tla-real-source/ExactDecimals.lean) ·
[Hashes and runner](../../../tests/semantics/tla-real-source/check.py)

| Source | Checked result |
| --- | --- |
| `1.0 = 1`, `1.25 = 5 / 4`, `1.10 = 1.1`, `0.001 = 1 / 1000`, `6 / 3 = 2` | `TRUE` |
| `1.05 = 1.5`, `1.25 = 1` | `FALSE` |
| `1.0 \div 1` | integer `1`, by integer conservativity |
| `2.5 \div 2` | integer quotient policy on `[real (5/2), integer 2]` |
| `1 / 0`, `TRUE / 2` | division policy on the original operands |
| `1.25 \in Real`, `7 \in Real` / `1.25 \in Int` | `TRUE` / `FALSE` |
| `Infinity` | `Value.infinity` ([Infinity](#infinity)) |
| Local `a / b == 42` | `5 / 4` gives 42 and `1.25` keeps its decimal value |
| `0.5` in the integer profile | rejected as an unsupported literal |

### Ordered-field fixture

The arithmetic gate also checks every attested Naturals and Integers member
against the profile table. The eight ordered-field members, `^` and `..` map to
real primitives. The other four keep the integer primitive, and the full-source
unit IDs have no interpretation. It checks resolved uses of `+`, `-`, `-.`, `*`,
`<`, `>`, `\leq`, `\geq`, `^` and `..` in both registries. All 49 definitions
have constant level.
[Source fixture](../../../tests/semantics/tla-real-source/RealArithmetic.tla) ·
[Lean gate](../../../tests/semantics/tla-real-source/RealArithmetic.lean)

| Source | Checked result |
| --- | --- |
| `1.5 + 2.25 = 3.75`, `0.5 + 1 = 1.5`, `1 - 0.25 = 0.75`, `0.5 * 0.5 = 0.25` | `TRUE` |
| `-0.5 = 0 - 0.5` | `TRUE` |
| `0.5 + 0.5` / `0.5 + 0.5 \in Int` | integer `1` / `TRUE` |
| `3 * 0.5` | `real (3/2)` |
| `2 + 3 * 4 - 1` | integer `13` |
| `0.5 < 1`, `1.5 \leq 1.50`, `2 > 1.99`, `-1 < -0.5` | `TRUE` |
| `1.5 < 1.50`, `0.1 \geq 0.2` | `FALSE` |
| `TRUE + 0.5`, `-{}`, `{} \leq 0.5` | `.add`, `.intNeg`, `.le` policy on the original operands |
| `{} \leq {}` | `TRUE` by the reflexive arm |
| `0.5 .. 2` | the set `intRange 1 2` |
| `0.5 .. 2.5 = 1 .. 2`, `-1.5 .. 0.5 = -1 .. 0`, `1.0 .. 3.0 = 1 .. 3` | `TRUE` |
| `0.25 .. 0.75 = {}`, `2 .. 1.5 = {}` | `TRUE`: no integer lies between the bounds |
| `1 \in 0.5 .. 1.5` / `0.5 \in 0 .. 1.5` | `TRUE` / `FALSE`: the range holds integers only |
| `TRUE .. 2.5`, `0.5 .. {}` | `.interval` policy on the original operands |
| `0.5 ^ 2` | `real (1/4)` |
| `1.5 ^ 3 = 3.375`, `0.5 ^ 2.0 = 0.25`, `(-0.5) ^ 3 = -0.125` | `TRUE` |
| `0.5 ^ 2 * 4`, `2 ^ 10`, `2.0 ^ 3` | integers `1`, `1024`, `8` |
| `0.5 ^ 0`, `0.0 ^ 3` | integers `1`, `0` |
| `2.5 ^ (-2) = 0.16`, `(-2) ^ (-3) = -0.125` | `TRUE` |
| `0.5 ^ (-1)`, `(-0.5) ^ (-3)` / `2 ^ (-1)` | integers `2`, `-8` / `real (1/2)` |
| `0.0 ^ 0`, `0.0 ^ (-2)`, `4 ^ 0.5`, `0 ^ 0.5`, `4 ^ (-0.5)`, `TRUE ^ 2` | `.pow` policy on the original operands |
| Local `a + b == 42`, `a < b == FALSE`, `a ^ b == 42`, `a .. b == 42` | `0.5 + 0.5` gives 42, `0.5 < 1` gives `FALSE`, and `0.5 ^ 2` and `0.5 .. 2` give 42 |
| `+`, `^` and `..` from a same-named `Naturals` signature under a foreign ID | rejected by level checking, and by lowering at each call site |
| `0.5 + 1`, `0.5 ^ 2`, `0.5 .. 2` in the integer profile | rejected as an unsupported literal at the operand |
| `2 ^ (-1)` in the integer profile | lowers to the attested `^`; `.pow` policy on `[2, -1]` |
| `0.5 .. 2` at the integer profile's `..` | `.interval` policy on `[real (1/2), 2]`, against `intRange 1 2` in the real profile (`parsed_integer_profile_interval`) |

With `--sany`, the pinned JavaCC parser accepts both fixtures and SANY gives
every listed definition constant level.

With `--tlc`, the gate runs the pinned TLC on three interval probes in
[`tlc/`](../../../tests/semantics/tla-real-source/tlc). The verdicts and the
differences from the real profile are:

| Probe | Pinned TLC | Real profile |
| --- | --- | --- |
| `1 .. 3 = {1, 2, 3}`, `2 .. 1 = {}`, `(-1) .. 1 = {-1, 0, 1}`, `-1 .. 0 = {-1, 0}`, `1 \in 1 .. 1` | all assumptions hold | the same sets (`realInterval_integer`) |
| `0.5 .. 2.5 = 1 .. 2` under `EXTENDS Reals` | error: "TLC can't handle real numbers", at `0.5` | `TRUE` |
| `TRUE .. 2 = {}` | error: `DotDot` cannot cast `BoolValue` to `IntValue` | `.interval` policy value |

TLC's integers are 32-bit and overflow is an error; the tagged integers are
unbounded. No TLC agreement is claimed for real bounds.

## Remaining work

- `^` at non-integral exponents (Fig. 18.5b). The printed predicate is
  unsatisfiable, so these cases need a stated reading of the reference first.
  Conjunct 3 fixes `0 ^ b = 0` for non-integral `b > 0`. Positive bases with
  non-integral exponents need a corrected monotonicity or continuity conjunct.
  Negative bases with non-integral positive exponents are in the domain but
  unconstrained. All of these keep the `.pow` policy here.
- `..` with an `Infinity` or `MinusInfinity` bound. Fig. 18.5b's `\leq` arms
  would give, for example, `1 .. Infinity = Int ∩ [1, ∞)`. These bounds are not
  interpreted, so the range keeps the `.interval` policy. The extended order
  now decides each `\leq` that such a range would need against `Infinity`.
- `\div` and `%` keep the integer contract with a positive integer divisor,
  where Fig. 18.6 states their equation. The reference `CHOOSE` can also have
  witnesses for some non-integral operands. Those cases are not modeled.
- `MinusInfinity`, `-Infinity` and the `-` arms. Designating `MinusInfinity`
  needs a reading of its order against reals, which the printed CASE omits.
  `Infinity \leq v` for a non-real `v` other than `Infinity` stays on the
  policy until then.
- Exponent notation and base-prefixed fractional parts. TLA+ has no exponent
  literal, and the parser rejects base-prefixed decimal pieces.
- A proof that the tagged operators on `SetData.reals` satisfy every
  `IsModelOfReals` conjunct, including least upper bounds of tagged sets.
- TLC does not evaluate reals or `Infinity`. No fixture is run under TLC. The
  `--tlc` probes compare integer ranges only and record TLC's rejection of
  decimals and of `Infinity`.

Run `python3 -I tests/semantics/tla-real-source/check.py` with the pinned Lean
toolchain, and add `--sany` and `--tlc` when a JDK and Ant are available. The gate builds
with `--wfail` and audits the transitive axioms of the reusable and source
theorems against `propext`, `Classical.choice` and `Quot.sound`.
