# Lem number primitives

Import `Silmaril.Logic.Lem.Library.Numbers.Thms`. The namespace is
`Silmaril.Logic.Lem.Library.Numbers`. The [Lem sources][lem] are pinned at
`3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`.

## Source and target operations

The executable catalogue extends [Scalar](../../../Silmaril/Logic/Lem/Library/Scalar/Defs.lean)
on the shared [FixedTypes](../../../Silmaril/Logic/Lem/Library/Numbers/FixedTypes.lean)
table. Source types remain distinct even when they use the same Lean carrier.

| Source keys | HOL4 | Isabelle2026 |
| --- | --- | --- |
| `nat`, `natural` powers, division and remainder | Natural numbers. At zero the quotient is zero and the remainder is the dividend. | Same |
| `int`, `integer` powers, absolute value and division | Unbounded integers. Floor quotient. Unspecified at zero. | Floor quotient. At zero the quotient is zero and the remainder is the dividend. |
| Conversions among the four types | Embedding, identity, or absolute magnitude for `natFromInt` and `naturalFromInteger` | Same |
| `int32`, `int64` | Modular arithmetic, signed ordering and conversion to integer, unsigned quotient and remainder | Same |
| Word power and greater-than | Ordinary power body, primitive greater-than | Primitive power, ordinary greater-than bodies |
| `Num_extra.integerDiv_t`, `integerRem_t`, `integerRem_f` | Floor quotient and divisor-signed remainder, including both names ending in `_t` | No representation or body |
| `Num_extra.naturalOfString` | `toNum` | No representation or body |

[Num][num] warns about negative inputs to magnitude conversions, but its
prover mappings explicitly take the absolute value. [Num_extra][extra] labels
two operations as truncating. Its HOL4 mappings give −7 divided by 3 a
quotient of −3 and a remainder of 2. HOL4 parses decimal strings by mapping
bytes through `UNHEX` and reducing each digit modulo ten. Consequently
`"f?A1"` gives 5001. The ordinary signed string parser and its recursive
helper are outside the primitive catalogue.

The reference equations are in HOL4's [arithmetic][nat], [integer][int],
[words][word], [integer_word][intword], [ASCIInumbers][ascii] and
[numposrep][digits] theories. See also Isabelle2026's
[Euclidean_Rings][idiv] and [Word][iword].

## Checking original installations

Import [Numbers.Installation.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Installation/Thms.lean).
For a Standard plan, its inclusion in the linking policy and the resulting
development, call `Installation.atSite? plan inclusion development site`
on a member of `CrossTarget.Scheduled.sites development.files`. For a plain
Standard link use `Component.refl plan.rules`. The [checker](../../../Silmaril/Logic/Lem/Library/Numbers/Installation/Defs.lean)
checks the written name, scoped scheme, publication and exact definition
step over the incoming catalogue symbol. The comparison declines ambiguous
keys without evaluating an operation.

- `Binding.installation` constructs a `Reconstruction.Whole.Installation`.
  A `val` has no written expression. `Binding.saved` identifies its original
  saved body and proves its runtime meaning from the preceding inclusion.
- `complete? plan inclusion development` demands a nonempty table, unique
  keys and exactly one checked specification per key. `Complete.covered`
  applies at every selected occurrence. `Complete.realized` gives the final
  runtime equation for every member of the transported table. Use `atSite?`
  for batches importing only part of the catalogue.
- Attach the installation reader to a Whole reader at the prepared carriers
  with `R.union (Installation.reader plan inclusion)`. Its law covers every
  restored input for the actual declaration. `Complete.matches` gives a
  matching installation for each selected site.
- `restored` proves the local equation for every input table.
  `linked` carries it through the actual suffix in every admitted model.
  For any equation compiler and target model satisfying the compiled
  definitions, `target_iff` reduces agreement with the reference operation
  to agreement at its one incoming symbol. This includes the existing
  HOL4 and Isabelle compilers. It leaves native printer equivalence and
  source claim truth as separate obligations.

The table includes the monomorphic number and string operations selected by
the plan. It excludes the separate scalar, polymorphic word and sized family
policies. Run `lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Installation.Tests`
for kernel checks with both targets and same-scheme substitution controls.

## Using the policy

Choose `Profile.isabelle` or `Profile.hol divZero modZero` before linking.
The latter takes two functions from integers to integers. HOL4's
`int_div_exists0` and `int_mod_exists0` constrain only nonzero divisors.
All aliases share the same two functions. There is no default for them.

`adapter p base` uses `rules p base` and `types base`. Compose it with
`Library.Adapter.adapter p.target (FixedTypes.extend base)`. For a
prepared table `D`, use `adapterAt p kept` when `Scalar.Realizes D` and
`FixedTypes.Realizes D` hold. The [tests][tests] also compose with the
directive and class adapters. Overloaded literals require an actual
`Num.Numeral` instance. Unary `~` needs its own dictionary.

The installer checks the local qualified key, scoped signature, exact
scheme, publication and freshness. It adds a definition over an unnamed
basis. It only publishes word types at their opaque declarations. Theory
imports remain obligations and introduce no semantic symbols.

- `installed` recovers the source specification and exact runtime value
  from a recorded job and a catalogue lookup. `installedIn` also requires
  that the other component cannot install that publication at that node.
  `scalar_excludes` proves this from disjoint keys for a plain specification.
- `Op.Realized.map` preserves the equation under any later linker extension.
  `Op.realized_iff` relates this invariant to equality of a closed
  public projection at its canonical key and scheme. The reverse
  direction also applies to ordinary source definitions.
- `Op.hol4_iff` and `Op.isabelle_iff` characterize satisfaction of an
  arbitrary closed Boolean observation of that symbol in the induced models.
  They use the realized equation and the actual lookup. These theorems do
  not certify backend text or execution in an external prover.
- `Profile.division_iff` proves both directions of the quotient equation
  with signed remainder bounds when the divisor is nonzero.
  `signedMagnitude` relates the formula in the ordinary integer-to-word
  bodies to modular conversion. `signedWord`, `wordDivision` and
  `toNum_eq` give the signed view, unsigned division and decimal equations.

## Agreement of installed primitives

[Agreement.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Agreement/Thms.lean)
compares two independent Standard links. Their prepared type tables
must agree and real operations must be enabled on both sides or neither.
The executable predicate `Agreement.admitted` requires both specification
jobs at the original qualified key and a matching entry in Scalar or
both Numbers tables. The possible keys in Num comprise 34 Scalar
primitives, 60 integer, word and rational primitives and 12 real
primitives. Admission is checked separately for each pair of links.

- `both` recovers one equation realized in both worlds. Each
  realization is preserved independently by `Op.Realized.map`.
  `binding` obtains both actual symbols at a common scheme.
- `reduct` proves equality of the two designated interpretations on
  this fragment. `satisfaction` transfers every sentence of the
  fragment between the induced HOL4 and Isabelle models.
- `entails` gives both directions of consequence under arbitrary
  translated premises, for every HOL4 name supply. The designated
  interpretation is the unique admitted Lem model on each side.
  Both [target translations](lem-cross-target.md) reflect and
  preserve entailment in the induced rooms.

The proof uses Standard's choices at zero for signed quotient,
signed remainder and reciprocal. It excludes `realSqrt`, the six
word keys with an ordinary body on one side, and the four HOL4-only
Num_extra primitives. Printer text is outside this theorem. In
particular, it uses the model's reduced rational projections.

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests
python3 tests/lem/library/numbers/replay.py /path/to/lem agreement
```

The kernel example proves carrier equality and both installations
for a parsed and jointly linked signed division. The pinned
[agreement replay](../../../tests/lem/library/numbers/Agreement.lean)
jointly checks the complete Bool, Basic_classes and Num sources.
The [joint check](lem-cross-target.md#bodies-excluded-by-both-selections)
also typechecks the excluded OCaml power bodies without installing them.

The replay uses `CrossTarget.Linked.typesEq?` for batches without
generated relation witnesses. Its success type carries equality of
the prepared carriers, matching real availability and a common binding
for each of 106 distinct keys. These discharge the hypotheses of
`Agreement.entails`. The kernel checks the success contract for any
input. Running the interpreter on the pinned sources checks acceptance.
The general agreement theorem also applies to independent source
batches with equal prepared carriers.

### Operations available only in HOL4

The [Num_extra specifications][extra] for `naturalOfString`,
`integerDiv_t`, `integerRem_t` and `integerRem_f` have no Isabelle
body or representation. The [shared registry](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean)
retains each source name and its checked type on that selection.
In particular, the warning on `naturalOfString` sees the same name
in both frozen namespaces.

- `Agreement.holOnly` checks the HOL4 specification job and table
  entry against a matching type-only key in the Isabelle registry.
  `holOnly_spec` recovers the live HOL4 equation. `Op.Realized.map`
  preserves it under extensions.
- `holOnly_absent` excludes both a value and a numeric family in
  every world extending into the checked Isabelle world.
  `holOnly_refuse` proves that joint runtime lookup fails for
  every spelling resolving to that key, including re-exports.

The kernel example checks all four specifications, the warning and
the re-exported spelling of `integerDiv_t`
after an `include import`. A request for `Num.integerDiv` succeeds.
The [full joint replay](#checking-the-mathematical-interpretation)
also requests the three ordinary decimal exports. Availability of
both signed parsers does not imply agreement on malformed inputs.

## Changing word width

The ordinary [Num conversions][conversions] take a signed reading at
the old width, then convert its magnitude and restore the sign.
[Conversions.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Conversions/Thms.lean)
proves this formula equals `BitVec.signExtend`. For positive width
`w`, the signed reading of a converted integer is exact if and only
if it lies in `[-2^(w-1), 2^(w-1))`. Widening followed by narrowing
always returns the input. Narrowing followed by widening does so
exactly when the original signed value fits in the smaller interval.

The signed test and modular negation in `int32Abs` and `int64Abs`
give the magnitude modulo the word size. At positive widths the
signed reading of the result agrees with the integer magnitude
exactly away from the minimum signed value.

- `abs_wide_iff` shows that for strictly increasing positive widths
  the operations commute except at the minimum. At −2147483648
  the 32-bit absolute value stays negative. Widening first gives
  a 64-bit absolute value of 2147483648.
- `abs_narrow_iff` shows that at decreasing or equal widths they
  commute exactly when the sign bit is unchanged or the narrowed
  result is zero or the minimum. Those two values are their own
  negations. Narrowing 2147483649 to 32 bits changes its sign and
  gives neither exception.

The [source proof](../../../Silmaril/Logic/Lem/Library/Numbers/Conversions/Source/Thms.lean)
links all six ordinary casts from `int`, `integer` and the other
word width. It keeps the original numeric instances and selected
printers and binds the less-than field of `Ord integer` directly.
`Source.equations` identifies each public export with `ofInt`
or `signExtend` at its original scheme and canonical key.
`Source.realized` proves all six equations in the same linked world.
`Source.roundTrip_iff` gives the precise signed range for recovery
when the two casts come from independently selected profiles.
None of the results constrains HOL4's two zero-divisor functions.
The [HOL4 interpretation of `words$sw2sw`](logic-hol4.md#signed-casts-through-a-shared-primitive)
also characterizes agreement with the linked narrowing and widening
functions by a law for each output bit at the selected widths.

[WordOrder.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/WordOrder/Thms.lean)
identifies the [32-bit][order32] and [64-bit][order64] comparison
and magnitude exports on all inputs. HOL4 installs signed greater-than
and greater-than-or-equal as primitives. Isabelle's inline definitions
apply the corresponding less-than operators with reversed arguments.
Both link the ordinary absolute value, retaining the numeral and
negation instances. Each excerpt binds the less-than-or-equal field
of the corresponding Ord instance directly.

- `equations32` and `equations64` prove the same signed comparisons
  and modular absolute value for either profile. The two `realized`
  theorems identify all three equations in one development per width
  so that extensions preserve them.
- `exact32_iff` and `exact64_iff` recover the precise exception
  for signed magnitude from the linked exports. The tests separate
  signed from unsigned order and strict from non-strict comparison.

The mathematical source replay below checks the actual ordering
dictionaries and tests the casts and absolute values at boundaries.
The native suites prove the signed-cast equation for all word
widths (`sw2sw` and `scast`), the absolute value formulas for
both generated functions, and the example at −2147483648.

## Signed conversion and word division

[Division.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Division/Thms.lean)
compares dividing the words and then taking the signed view with
dividing the two signed integers. Let `x` and `y` be the signed values
at width `w ≥ 2`. The table gives necessary and sufficient conditions
for agreement in each profile.

| Divisor | Quotients agree | Remainders agree |
| --- | --- | --- |
| Positive | `x ≥ 0` or `y = 1` | `x ≥ 0` or `y` divides `2^w` |
| Negative | `x = 0` or `x = y` | `x = 0` or `x = y` |
| Zero | Integer quotient at zero is 0 | Integer remainder at zero is `x` |

For a positive divisor above one the unsigned quotient fits in the
nonnegative half of the word. A negative dividend therefore changes
the sign of the result. The corresponding dividend representatives
differ by `2^w`, which explains the divisibility condition for the
remainder. A negative divisor occupies the upper half of the unsigned
range, so the word quotient is zero or one. The remainder theorem
also holds for widths below two.

[Division.Examples](../../../Silmaril/Logic/Lem/Library/Numbers/Division/Examples.lean)
checks both routes in the same Lem client. It uses the original
class and both instances for 32-bit `div` and 64-bit `mod`.
For −1 and 2 the quotients are 2147483647 and −1. Both remainders
are 1. Changing the divisor to 3 gives remainders 0 and 2.
The equations hold for arbitrary HOL4 zero-divisor choices.

[Division.Literals](../../../Silmaril/Logic/Lem/Library/Numbers/Division/Literals.lean)
checks `(~4294967297) div 2` at `int32`. The magnitude wraps to
1 before negation. `high_eq` gives 2147483647. Two named assertions
test whether the result is positive or negative. `hol4_iff` and
`isabelle_iff` establish the first and refute the second in the
development's target rooms for either profile and any HOL4 name supply.
The native prover tests also check the underlying word equations at
every width and the overflowing numeral example at 32 bits.

## Signed decimal strings

[Decimal.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Thms.lean)
compares the two signed conversion formulas in Num_extra. Both remove
one optional ASCII minus. HOL4 then uses `naturalOfString`. The Isabelle
body reverses the remaining byte list and evaluates the units-first
recurrence `digit + 10 * rest`. Only the decimal characters have
successful digit cases. The equations use one parameter for the integer
result of the single `failwith` call. Isabelle's [support theory][failwith]
declares the symbol and marks it for code abortion. Its logical value
at that input and result type is unspecified.

- `agrees_iff` proves agreement for every failure value exactly when
  every remaining byte is a decimal digit. The empty string and a minus
  alone both give zero. `failure_independent_iff` shows that changing the
  failure value affects every magnitude containing a non-digit.
- `fixed_iff` proves agreement at a given failure value exactly when
  every non-digit in the magnitude has that decimal residue in HOL4.
  `possible_iff` proves existence of a suitable failure value exactly
  when all such residues are equal. Outside 0–9 all deviations have
  the same sign. Inside that range one can compare digits modulo ten.
- `scalar_iff` gives the exact condition in Scalar's interpretation,
  where the integer point is zero. Each non-digit must also contribute
  zero to HOL4's decimal accumulation. On `"f?A1"` the values are 1
  and 5001.
- [Extra](../../../Silmaril/Logic/Lem/Library/Numbers/Extra.lean)
  proves these comparisons with the actual imported HOL4
  `naturalOfString` symbol and the scalar `failwith` interpretation.
  The adapter installs no substitute for the ordinary source bodies.
- The same import exposes `Extra.division_iff` for the two names
  ending in `_t`. It proves the division equation and divisor-signed
  bounds for a nonzero divisor. `remF_eq` identifies the two remainder
  functions everywhere. `at_zero` recovers the profile parameters.

[Decimal.Source](../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Source.lean)
links the original digit branches in both profiles and the original
HOL4 signed body with the String constructors and pattern registration.
`Digits.equation` proves that the imported function is `ofChar 0`
on every byte. The zero is Scalar's integer point. `HOL4.equation`
proves the whole signed conversion formula on every byte string.
`HOL4.fixed_iff` compares the imported parser with Isabelle's formula
for an arbitrary failure value.

[Decimal.Isabelle.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Isabelle/Thms.lean)
also checks the original Isabelle body, the cons-first helper,
the arithmetic instances and both List reversal bodies.
In `Decimal.Source.Isabelle`, `helper_cons` recovers the recursive
equation of the exported function and `equation` identifies the
signed parser on every byte string. `agrees_iff` compares the two
linked parsers in the scalar interpretation. `signed_realized` in
both namespaces makes their equations available to later imports
and target observations. `Source.readSigned` proves that both
parsers recover every integer displayed by
[`Strings.signedDecimal`](../../../Silmaril/Logic/Lem/Library/Strings/Signed/Thms.lean).

The replay also proves the signed formulas for the generated
[HOL4](../../../tests/lem/library/numbers/Decimal.sml) and
[Isabelle](../../../tests/lem/library/numbers/NumberLaws.thy)
functions on all strings. HOL4's `UNHEX` has the ASCII ranges
in `unhex`. Both kernels prove the 48–57 range and single failure
case of `integerOfChar`. The helper on reversed input is a left
fold. HOL4's `digits` proves that this fold gives the same integer
as `toNum` on every decimal magnitude. Its `disagreement` proves
that exchanging the two paths changes the result on `"f?A1"`,
even though the helper and the selected parser live in the same
generated theory.
`Extra.malformed` proves that **no** failure value can make the two
formulas agree on `"f?A1"`. Both native provers check this example
on their generated definitions. The HOL4 residues of `f` and `?`
are 5 and 0. Isabelle applies the same function to the same message
in both cases.

## Rationals and mathematical reals

Import `Numbers.Rational` for an executable extension of the catalogue.
`Rational.catalogue p z base` adds 13 operations on Lean's reduced
fractions. The [HOL4 fraction][frac] type admits only positive
denominators. Its reciprocal at zero applies `abs_frac` to the excluded
pair (0,0). Supply one rational `z` for this inverse. Division by zero
multiplies the dividend by `z`. Isabelle takes `()` and gives zero.
`Rational.divide_iff` characterizes division by any nonzero divisor.

The projections use the reduced signed numerator and positive denominator
embedded in the integers. `Rational.reconstruct` proves the reconstruction
tested by Num for every rational. Isabelle uses [quotient_of][irat]. HOL4
has [RATN and RATD][rat], with a natural denominator. Lem prints
`Numerator` and `Denominator` instead. The model supplies the reduced
projections. Both spellings remain free in the generated HOL4 assertions.
The native replay below checks the effect of this difference.

There is also a semantic difference at a zero denominator. HOL4's
`rat_cons_def` passes the pair (0,0) to `abs_frac`, just as `rat_minv 0`
does. Thus the `rat_cons` printer for `rationalFromFrac n 0` gives `z`.
The ordinary Lem body divides two embedded integers and gives `n * z`.
`Rational.hol_fraction_iff` proves that its division formula agrees
with the interpretation of the signed pair in `rat_cons_def` exactly
when `d ≠ 0`, `z = 0` or `n = 1`. `Rational.isabelle_fraction`
gives unconditional agreement with Isabelle's `Fract_of_int_quotient`.
[Fields.Fractions][fractions] checks the ordinary body, its actual
`NumDivision` instance and the selected printers in the Lean kernel.
In `Rational.Examples`, `hol_printer_iff` and `isabelle_printer`
prove these same agreements directly for the exported function.
`hol_printer_all_iff` characterizes agreement on all inputs by
`z = 0`. `reconstruct` applies the parsed function to the imported
numerator and denominator and returns the original fraction. With `z = 3`, the linked value of
`rationalFromFrac 5 0` is 15. Its HOL4 printer would give 3.

Import `Numbers.Fields.Thms` for `Fields.catalogue p z empty base`.
It includes the rational catalogue and adds 13 operations on mathematical
reals. The real interpretation is noncomputable. Both tables provide
`.rules` and `.adapter` with the same installation and preservation
theorems as the integer table. Neither adds floating-point types. Num
prints unresolved `XXX` and `???` for those heads.

- Isabelle's [div][irings] and [/][ifields] refer to the same field operation.
  Its [sqrt][iroot] is odd. The model uses the negative square root of the
  magnitude on negative inputs.
- [HOL4 sqrt][real] selects a witness for a predicate that is empty for
  every negative input. Supply a single real value for that empty choice.
  `Fields.hol_sqrt_choice` recovers the source choice expression at
  Lean's Hilbert choice for the empty predicate. Both targets have the same
  unique nonnegative square root on nonnegative inputs.
- [HOL4 flr and clg][floor] resolve to integer floor and ceiling at the
  stated result types. [Fields.Examples][roots] links all real primitive
  specifications, their printers and the ordinary `integerSqrt` and
  `realFromFrac` bodies with symbolic choices for both targets.
  `root_iff` proves the square
  bounds for nonnegative input and candidate. `root_five` proves the value
  in Num's `integer_test29`. Both ordinary functions retain their
  original `val` declarations and are exported at the declared schemes.

### Integer square roots on all inputs

`Fields.Examples.root_eq` identifies the parsed `integerSqrt` with
`Fields.integerRoot`. This computable function uses `Nat.sqrt` and takes
the floor of HOL4's empty real choice as a parameter. It has no installation
rule. Both profiles give the floor of the square root on nonnegative input.
Isabelle at `-(n + 1)` gives `-(Nat.sqrt n + 1)`. HOL4 gives the same
integer `k` for every negative input.

`root_agrees_iff` gives the exact interval of agreement. At a negative
input `i` it requires `k < 0` and `(k + 1)^2 < -i ≤ k^2`.
`root_distinct` proves inequality of the imported functions for every
choice of the parameters. Isabelle distinguishes −1 from −2.
The [HOL4 proofs](../../../tests/lem/library/numbers/Roots.sml)
and [Isabelle proofs](../../../tests/lem/library/numbers/NumberLaws.thy)
check the square bounds, the behavior on negative inputs and the resulting
discrepancy directly on the generated definitions.

## Powers

[Powers.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Powers/Thms.lean)
proves uniqueness in both directions for the two ordinary signed
power recurrences. The solution uses a natural power of the base or,
for a negative exponent, a natural power of its reciprocal.
`real_iff` identifies the solution with integer exponentiation.
`rational_iff` uses the profile's actual division rule.
`rational_agrees_iff` proves that the two rational solutions agree
at a given base and exponent exactly when the exponent is nonnegative,
the base is nonzero or the selected HOL4 reciprocal of zero is zero.
In particular, a negative power of rational zero in HOL4 can depend
on this choice. The signed formulas install no functions.

[Powers.Examples](../../../Silmaril/Logic/Lem/Library/Numbers/Powers/Examples.lean)
links the two Isabelle word primitives in separate slices using the
original `NumPow` class, instances and inactive HOL4 bodies.
`modular32` and `modular64` give the values of clients of the overloaded
operator for every base and natural exponent. The standard executable
test uses both instances together. Raising two to the power 32
distinguishes the two widths.

[Powers.HOL4.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Powers/HOL4/Thms.lean)
links both ordinary HOL4 word powers in a single excerpt. It imports
the original `gen_pow_aux` and `gen_pow`, the numeral instances, and
the natural division and remainder instances. It uses the selected
structural equality from Basic_classes. Num opens only Basic_classes
and binds the less-than field of `Ord nat` directly. The source
replay checks this binding against the field in the original instance.

- `agrees` proves that both public HOL4 projections succeed and equal
  the two Isabelle clients as functions. `modular` gives the values at
  any two bases and any natural exponent. Signed division and remainder
  at zero are arbitrary.
- `realized` exhibits a successful development with both equations
  at their original keys. Use `Op.Realized.map` and the observation
  theorems above for later extensions. The two reference operations
  used to state these equations are never installed by this link.

The proof identifies the parity test in the linked recursive function
through Leibniz equality at the natural numbers. It then specializes
`Recursion.NatMatch.square_eq_pow` to the word monoids. The outer
test for a negative natural exponent always fails.

The [HOL4 proofs](../../../tests/lem/library/numbers/Powers.sml)
establish the reciprocal formulas and word power laws on the generated
definitions. The exponent remains an unbounded natural number.
The accumulator in `gen_pow_aux` is multiplied by the current base
exactly for odd exponents. The proof splits the exponent into
`e mod 2 + 2 * (e div 2)` and applies induction to `e div 2`.
The [Isabelle proofs](../../../tests/lem/library/numbers/NumberLaws.thy)
also show that this algorithm computes powers in every multiplicative
monoid. Both backends give the same modular word formula as Lean.
The [Lean source rule](lem-recursion.md#literal-and-offset-matches-on-a-polymorphic-functions-nat-argument)
also checks the ordinary `gen_pow_aux` body, preserving the multiplication
order even for operations without algebraic laws. The
[native equation](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Power.lean)
characterizes equality of the higher-order algorithms for different
branch tests. On a nontrivial carrier the tests must agree at all
exponents of at least two. For
[rationalPowInteger][ratpow] and [realPowInteger][realpow], the
[signed recursion checker](../../../Silmaril/Logic/Lem/Recursion/Signed/Check.lean)
validates the tests against integer zero and the unit steps towards
zero. Both branches take the recursive result as the first operand.
The checker retains the initial value, product and division selected
in the source. The absolute value of the exponent decreases.
`Recursion.Signed.Program.valid_iff` gives the unique solution of
the checked equation at a fixed interpretation of the imports.
`Recursion.Signed.targets_iff` compares the corresponding HOL4 and
Isabelle equations under that interpretation.
The [signed kernel examples](../../../Silmaril/Logic/Lem/Recursion/Signed/Examples.lean)
identify both selected exports with the solutions above. Their
preludes use explicit aliases for the arithmetic and comparison methods
and allow every HOL4 rational inverse of zero. The full replay below
checks the original instances together in the standard interpretation.

## Printer sites and absent operations

`Numbers.Sites.Thms` supplies a metadata component. Compose
`Sites.adapter C D` **before** the general directive rules. The
[standard linker](lem-standard.md) already includes this component.
Its HOL4 profile uses zero for the rational inverse at zero, and uses
zero and the dividend for signed quotient and remainder at zero.
These are model choices.

- A recognized numerical function printer needs the exact target token,
  formal positions, scoped annotations, canonical key, live scheme and
  saved body. The original target directive stays in the job.
  `Records.body_after` transports that original body through any extension.
  A matching printer cannot establish a semantic equation or replace an
  ordinary definition. HOL4 overloads `~` for two scalar negations at
  the stated signed schemes.
- Type printers check the scoped type, backend head and word width.
  To retain the two unused nominal float heads, explicitly select
  `C.withFloatHeads`. This leaves their meanings to the supplied
  type model and records the unresolved `XXX` or `???` text.
- `Records.signature` recovers the source type judgment and
  `Elaboration.Unavailable.specPub` for each unmapped Isabelle
  specification. `Records.absent` gives absence from the runtime
  at the site. A use of the function will fail to link.
- `Sites.preserves` proves frame identity for every accepted site.
  `Sites.excludes` discharges the disjointness premise for all named
  installations.

## Replay

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Tests +Silmaril.Logic.Lem.Library.Numbers.Fields.Tests
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Sites.Tests +Silmaril.Logic.Lem.Standard.Defs
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Extra +Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Thms
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.WordOrder.Thms
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Division.Literals
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Thms
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Thms
lake env lean -DwarningAsError=true --run tests/lem/library/Numbers.lean /path/to/lem
```

The replay hashes and parses both original files, rejects overlapping
keys and selected ordinary definitions, and links a slice of specifications,
printer sites, opaque declarations and theory imports. It checks 68 HOL4
and 62 Isabelle exports beyond Scalar, including rationals. It compares the residual
specifications without bodies against the kernel-checked real slice and
the four unmapped Isabelle declarations. It compares the kernel
examples' rational, real, word order, power, cast, division and
Num_extra declarations against the original source spans.
`Standard.linkFiles` then checks 696 HOL4 and 706 Isabelle Num nodes
and 16 Num_extra nodes on each target. These counts include nodes
inactive at the selected target. The tests use the original classes,
instances, overloaded negations, successors, conversions and fraction
constructor. They check actual availability of the four Num_extra
specifications. Deliberately false assertions distinguish unsigned
division, floor division and a selected inverse of zero.

A second standard replay uses **29 of 31** Num_extra declarations,
including both signed parser bodies, the recursive helper in its
original row order and the termination directive. It checks all
256 bytes, both upstream signed examples, empty and malformed
strings and a large integer.
The String excerpt opens only List. The standard replay retains
its actual imports.

Full structural equality in Basic_classes requires predicate
quantification. The executable signed replay omits the two equality assertions.
The recursive powers, full ordering instances, mathematical reals
and upstream assertions also remain outside the executable Num replay.

### Checking the mathematical interpretation

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Agreement.Tests +Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
python3 tests/lem/library/numbers/replay.py /path/to/lem lean
python3 tests/lem/library/numbers/replay.py /path/to/lem lean --extra
python3 tests/lem/library/numbers/replay.py /path/to/lem agreement --extra
```

This mode needs only the pinned source files. It checks the digest of
the ten-file bundle, loads the complete Bool and Basic_classes files
and checks Num with `Standard.linkFiles`, which includes the
[adjacent inline override policy](lem-directives.md#an-unavailable-inline-default).
The [test driver](../../../tests/lem/library/numbers/Link.lean)
passes the original Num file without filtering its declarations.

| Target | Original Num nodes | Assertion sites checked | Primitive schemes |
| --- | --- | --- | --- |
| HOL4 | 1428/1428 | 367/367 | 111 |
| Isabelle | 1428/1428 | 367/367 | 109 |

The node count includes declarations inactive on the selected target.
The driver checks each primitive scheme and compares the ordered list
of assertion keys and expression spans with the original file. These
checks establish that the statements elaborated. The independent
prover runs below check the printed conclusions.

Use `--extra` or its alias `--full-imports` to check **all ten
unchanged files**, including all 434 List declarations. In this
mode both profiles pass with all **31/31** Num_extra declarations
and **2/2** assertion sites. The `lean` driver checks the four
HOL4 primitive schemes and printers, the four type-only Isabelle
entries, the recursive helper and the automatic termination
request. It exercises all three ordinary decimal exports, checks
that none has a primitive key and stops at the first rejected
declaration on each target.

The `agreement` driver checks the ten files jointly, including
source alternatives, availability and the namespaces at shared
obligations. Its success type carries the 106 shared Num bindings
and a positive `Agreement.holOnly` check for each of the four
one-sided keys. The pinned run also confirms that all three
ordinary Num_extra exports pass joint lookup. Both replay modes
reject partial power selections with `--extra`.

Use `--focus` for just the numerical prelude and ten downstream power
assertions. Each numerical replay checks the polymorphic schemes of
[gen_pow_aux and gen_pow][genpow], the three recursive installation
sites and the absence of primitive replacements there. They check the
selected word and field power schemes, ordinary bodies, printers and
termination requests. A termination directive supplies no proof.

The driver evaluates both exported rational power functions at
integer and fractional bases, including zero, with exponent magnitudes
from 0 to 8. Negative exponents use the reciprocal. The standard HOL4
interpretation sets the reciprocal of zero to zero. The full run also
checks all six signed casts and both absolute values around powers of two.

For a partial replay, use `--powers` followed by the exact group names
to retain from `gen_pow_aux`, `rationalPowInteger` and `realPowInteger`.
The driver removes the other groups and their dependents. Both targets
report their first failure and the script fails if either link fails.

The test-only [Logical](../../../tests/lem/library/numbers/Logical.lean)
module exports `Silmaril.Logic.Lem.Tests.Numbers.reals t` and
`predicates`. The kernel verifies `reals_eq` and `predicates_eq`
against `Standard.fullReals t` and `Standard.fullPredicates`.
The driver's `link_eq` covers the entire result on any list of files.
Every real function comes from the published list at a checked index
and type. The equality includes the function, key and observation.
The interpreter can construct these tables without calling a real
operation or quantifier. There is no external evaluator for either
kind of function. Calling one fails. The script compiles this test
module in a temporary directory and adds that directory to
`LEAN_PATH` for the interpreter.

### Native prover checks

The [standalone tests](../../../tests/lem/library/numbers/) check signed
division, fixed-width words and fractions against the reference
theories. HOL4's `fraction_agrees_iff` quantifies over all integer
numerators and denominators. Isabelle checks `Fract` and the root
convention. Run these separately from the Lean replay with Isabelle2026
and a configured [HOL4 checkout][rat] at
`b92a6db59ff2b41870fb3481adec0323bdb8803f`.

```sh
isabelle build -d tests/lem/library/numbers Lem_Numbers_Check
out=$(mktemp -d)
cp tests/lem/library/numbers/Holmakefile tests/lem/library/numbers/NumbersCheckScript.sml "$out/"
(cd "$out" && "$HOLDIR/bin/Holmake" NumbersCheckTheory.uo)
```

### All generated assertions

[replay.py](../../../tests/lem/library/numbers/replay.py) builds both
modules and their imports with the pinned Lem compiler in a temporary
directory. It checks hashes of the ten original files, generated theories,
auxiliaries and prover support files. It checks the list of assertion
names against the original files in order. Use Python 3.12 or newer and
build the compiler with `make bin/lem` in the Lem checkout. The Isabelle
run also needs the [Word_Lib release][afp]. Its SHA-256 is
`39e11c2136077e8187f0b29fcf1c8e4698b0108eabc77ee1389633a80024908b`.

```sh
python3 tests/lem/library/numbers/replay.py /path/to/lem hol
python3 tests/lem/library/numbers/replay.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

| Printed assertions | Isabelle2026 | HOL4 |
| --- | --- | --- |
| Num | 367 closed | 365 closed, 2 instantiated |
| Num_extra | 2 closed | 2 closed |

The Isabelle replay retains the generated definitions and statements.
It replaces the assertion methods with proofs using simplification,
`code_simp` and square-root bounds. It rejects open results and checks
transitive oracle dependencies with `Thm_Deps.all_oracles`.

The HOL4 replay sets `LEMLIB` so the compiler avoids reserved names.
It ports the generated calls to `Lib.with_flag` to `HOLFlags.with_bflags`.
[Assertions.sml](../../../tests/lem/library/numbers/Assertions.sml)
replaces the auxiliary test runner and loads [Lem's support theory][lemhol].
The tests prove `w2int w = w2i w` for every word width and identify
all four generated `FromInteger` and `FromInt` functions with `i2w`. They discharge the
termination hypotheses of both signed power equations by the measure
`Num (ABS e)`. Each saved assertion must have the expected closed
conclusion, no hypotheses and no oracle tag other than `DISK_THM`.

Only `rational_test28` and `rational_test29` require substitutions.
The checker proves both with `RATN` and `int_of_num ∘ RATD` and refutes
both with constant projections returning 0 and 1. Hence the universally
quantified printed statements are false. These tests of the generated
prover statements are independent of Lean linking. They do not verify
the compiler or equate its printer choices with the ordinary source bodies.

### Reading numerical propositions

Add `--readback hol.fields` or `--readback isa.fields` to the
native checks above to save the 231 Num and two Num_extra
propositions whose labels contain neither `int32` nor `int64`.
The [shared readers](lem-emitted.md) check the qualified type heads
and preserve constant names, ground types, applications and bound
indices. The script checks the ordered headers and SHA-256 of each
export. An integer has the tag `int`, a rational `rat`, a real
`real` and a byte `char`. The Isabelle positive digit constructors
use `num`. The tags select Core types for reading. They supply no
equations for constants and introduce no Lem source names.

There are 233 `claim` rows from each prover. The two instantiated
HOL4 rows also have an `open` row each, of function type. The reader
checks the exact two free names and types, then abstracts
`Numerator` first and `Denominator` second over the original term.
The resulting function has no theorem asserting its universal truth.

Use `--readback FILE --include-words` for the complete native
export. It includes 136 additional Num claims. The shared readers
recognize only two fixed widths. HOL4 uses a Boolean `fcp.cart`
indexed by five or six `fcp.bit0` constructors over `one.one`.
Isabelle uses `Word.word` at five or six `Numeral_Type.bit0`
constructors over `Numeral_Type.num1`. The tags `word32` and
`word64` select the existing Num types at the exact widths.
The script verifies both the full and the filtered exports before
writing either file. There are 371 full HOL4 rows and 369 Isabelle
rows. The paired commands accept either export.

### Checking the ordered numerical batch

Use the two outputs of `--readback FILE --include-words` for the
whole development. The two smaller exports still work. The optional
`--certificate` files can be checked again with `lake env lean`
and imported as ordinary Lean modules. To include the HOL4
principal types, add `--schemes hol.schemes` to both the native
full readback and the HOL4 paired command.

```sh
lake build --wfail +Silmaril.Logic.Lem.Library.Numbers.Emitted.Tests \
  +Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Tests \
  +Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Tests \
  +Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Tests \
  +Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Tests \
  +Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Tests
python3 tests/lem/library/numbers/replay.py /path/to/lem paired --fields hol.fields --certificate HolNum.lean
python3 tests/lem/library/numbers/replay.py /path/to/lem paired --fields isa.fields --certificate IsaNum.lean
```

[`Batch.check`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Batch/Defs.lean)
uses the actual linked source claims. `Batch.numerical` selects
both modules with every label. The original `Batch.selected`
excludes labels containing `int32` or `int64`. The driver chooses
the selection from the digest of the export. On HOL4 it inserts the two open reads
directly after their closed instances. The numerical comparisons below can
pair false propositions too. The batch accepts only true closed
claims and checks the additional functions separately.

- [`Batch.ordered`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Batch/Thms.lean)
  proves uniqueness of the selected source keys and a comparison at
  every corresponding position. The driver also checks the pinned
  counts and rejects swapped, duplicated and missing rows.
- `Batch.claim` gives, for **every selected source job**, a matching
  row, the typed comparison, source truth and native truth in the
  corresponding interpretation. `Batch.complete` specializes this to
  all labels in either module. `Batch.origin` gives truth in the
  assertion's original world. `Batch.targets` gives satisfaction of
  the linked source assertion in both induced institutions for every
  HOL4 name supply. `Batch.raw` identifies the additional HOL4
  reads at the exact function type.
- The hypothesis is success of the executable batch check. The
  complete ten-file run tests success in the Lean interpreter.
  The theorems about successful checks are kernel proofs. The
  driver checks **each literal native row** separately in the kernel,
  independently of linking. The generated `NumReadback.hol` and
  `NumReadback.isa` namespaces expose `fields_claim_<label>` and
  `claim_<label>`. For real claims, `Reals.readTruth_eq` proves
  that evaluation of the exact predicate gives the value over ℝ.
  The two HOL4 open reads have separate syntax equations.
  The driver also verifies the source and readback bundle hashes.
  No result here equates the two native proof kernels or certifies
  the external compiler.

### One model per prover for all 369 claims

Import [`Emitted.Joint.Thms`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Thms.lean).
In each full certificate, `numerical_count` and `numerical_joint`
have no hypotheses. One Isabelle/HOL room validates all 369 closed
readings. One HOL4 kernel model validates the 367 originally closed
claims and the two intended instances. **That same HOL4 model
refutes the universal closures of both original open readings.**
The [HOL4 replay](../../../tests/lem/library/numbers/Readback.sml)
exports both functions in addition to the closed theorems.

| Full export | Rows | Qualified names | Ground instances | Constant occurrences |
| --- | ---: | ---: | ---: | ---: |
| Isabelle2026 | 369 | 46 | 113 | 6,225 |
| HOL4, including both open terms | 371 | 102 | 126 | 9,715 |

**From the source.** `Joint.check` matches the closed rows in order
to every selected key in the link, checks uniqueness, and uses the
three operand and body comparisons described below. It does not
require the propositions to be true. `Compared.origin` gives
equality of Boolean values at the exact named lookup in the
declaration-time world. `Hol.shared_sources` and `Slots.shared_sources`
give one model in which all those comparisons preserve and reflect
satisfaction. HOL4 additionally requires successful typed resolution,
which the full certificate proves on every literal row. A false
comparison such as `0 = 1` can pass comparison while failing
validation. The generated `numerical_sources` theorem needs just
the success of `Joint.check` for these rows. It uses the independent
kernel proofs of the native values to conclude truth of every named
source assertion and joint native satisfaction.

`Joint.check_ordered` gives the duplicate-free list of source
keys and a comparison at every position. In the reverse direction,
`Joint.check_named` finds the named source job for any closed export
row and proves equality of values, even for a false assertion.
The paired regression checks the entire singleton batch for
`0 = 1` and rejects it at validation.

**From the targets.** [`Row.exact` and `Row.value_eq`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Values.lean)
preserve the full body, name, ground type and value as each tree
is moved into a common signature. Every used instance has a value
before totalization. Agreement includes function values on unused
arguments, binders and repeated occurrences across the three tables.
In particular, the Isabelle tables all encode positive `num` by
its predecessor. Using the previous direct natural code in the
projection or real table alongside the discrete code would assign
two different values to `Num.num.One`. Only native digit decoding
adds one. Source numeral payloads are unchanged.

- [HOL4](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/HOL4.lean)
  checks visibility and the substituted principal type at each
  constant. Intrinsic equality uses `Basic.eqT`. The existing
  Cartesian word bijections, ordinary scalar and list carriers,
  and full function spaces give an injective translation of
  monotypes. `Hol.Supports` assigns the required values at
  recognized declarations. `Hol.Raw.function_eq` identifies each
  open term on every pair of functions. `Hol.Raw.instantiated`
  identifies its projected value and the closed row with the
  original named source value. `Raw.iff` expresses universal
  closure as equality to the constant-true function. Constant
  projections 0 and 1 falsify each closure.
- [Isabelle](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Isabelle.lean)
  uses one slot per qualified name and monotype and one layout
  including the binder domains. `Slots.consistent` provides a
  model and carrier bijections realizing the equations. The
  representation is at the ground instances used here.

**Equations and their limits.** [`Operation.law_iff`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Equations.lean)
characterizes six interpreted functions by equations on all inputs.
`Hol.aligned_iff` and `Slots.ofEquations` transport these equations
and the specified values of the other used instances through the
carrier bijections. They give sufficient conditions on a given
external interpretation. No assertion is a model law.

- The full driver recovers the two installed signed powers, their
  recursive bodies, initial value and both selected methods.
  `rationalPower_eq` and `realPower_eq` use uniqueness of the
  signed recursion. The driver rejects switched methods.
  `realFraction_eq` and `integerRoot_eq` use the actual named
  definitions and their installed primitive compositions.
  `rationalFraction_eq` compares the constructor in the projection
  claims. The decimal equation uses the selected target and its
  failure convention. The [decimal source proofs](../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Isabelle/Thms.lean)
  cover all strings on their own links. The complete numerical
  link compares the actual two decimal claims at their operands.
- `common_inverse` and `hol_fraction_all` show why the joint HOL4
  interpretation fixes the rational reciprocal of zero to zero.
  Any other choice changes the full division function and breaks
  agreement of the fraction printer with the ordinary body at
  some zero denominators. Tests 28 and 29 alone do not force
  this choice. Agreement for the 369 claims also does not
  identify the provers' integer square roots on negative inputs
  or their parsers on malformed decimals.

**Kernel and interpreter boundary.** The complete ten-file
association and the selected installation checks run in the
interpreter. The conditional soundness theorems and the literal
native certificates run in Lean's kernel. To also prove
unconditional *named source* comparisons for tests 28 and 29, add
`--kernel-projections` to either full paired command. This checks
the parse and Standard link of the [specified source lines](../../../tests/lem/library/numbers/projections.py)
from Bool, Basic_classes and Num. `Source.Shape.recover` derives
the signed literal values from their syntax, the installed scalar
methods and the selected dictionaries. The certificate exposes
`Projection.accepted`, `paired28`, `paired29`, `named`, `agrees28`
and `agrees29` against the same fields used by `numerical_joint`.
This slice omits unrelated declarations, imports and directives.
It does not prove that the interpreter succeeded on the complete
link. No single kernel certificate of the entire ten-file source
run or formal verification of either native exporter is claimed.

#### Deriving the projections and preserving existing models

[Transport.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Transport/Thms.lean)
identifies the rational projections from the native laws. HOL4 uses
[`RATD_NZERO`, `gcd_RATND` and `RATN_DIV_RATD`][rat].
Isabelle uses the [positive denominator, coprimality and
`Fract_quotient_of` equations][irat] for `quotient_of`. The proof
constructs a reduced rational from the proposed coordinates.
Reconstruction identifies it with the input, so both coordinates
are unique. HOL4's denominator is natural and is converted to an
integer by the printed `int_of_num`. This argument holds for **any**
HOL4 reciprocal at zero.

- `Coordinates.hol_source` and `Coordinates.isabelle_source`
  characterize equality to the two values obtained by looking up
  the installed Num primitives at their schemes. `Hol.projections_used`
  and `Slots.quotient_used` prove that the typed references occur
  in the decoded claims. `Hol.Raw.projected` applies the open term
  to the actual model functions and proves agreement with the
  named source. `Slots.quotient_source` identifies the entire pair
  function in the common layout.
- Each full certificate also exports `numerical_installations`.
  It takes the same single `Joint.check` hypothesis as
  `numerical_sources`, proves there are exactly 369 selected keys,
  and obtains both reconstruction jobs in **that link**.
  `Joint.check_projection` recovers the installation using the
  fourth field of the decoded header. The certificate proves row
  membership and the two distinct labels by conversion. Both
  projection functions agree on all inputs in one model of the
  entire batch. On HOL4 the theorem also applies the two open
  terms to those functions and equates the results with their
  named source values. The model still refutes both universal
  closures. No independent assumption about the two source jobs
  or the truth of any assertion is needed.
- With `--kernel-projections`, `Projection.joint` proves these
  function equalities for both source jobs on the three-file slice
  in the model satisfying all **369** closed readings. On HOL4 it
  also instantiates both open terms in that model and retains both
  negative universal results. The theorem has no input hypotheses.
  [The regression](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Transport/Tests.lean)
  substitutes (8, 4) at the rational 2. Both reconstruction tests
  still pass, but coprimality fails. Assertion truth alone cannot
  identify the projections.

The full HOL4 certificate also exposes `numerical_extends`.
At the same type families, a kernel model can preserve its entire
reduct to a parent signature and realize all the used instance
laws exactly when the parent's visible instances already satisfy
the equations on the overlap. The preserved values include every
substitution of each visible scheme. The required equations range
only over the ground instances in the closed claims and both
open terms. `Hol.SatisfiedOn` expresses this smaller alignment.
The test rejects a parent that fixes `RATD` to zero.

For a **common visible signature**, shared qualified names must
also have identical principal schemes. This additional condition
and the overlap equations are necessary and sufficient by
[`Hol.extend_visible_iff`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Transport/Rooms.lean).
`Hol.SatisfiedOn.map` preserves the positive and negative results
in any such larger room. `Hol.Resolved.source_map_iff` and
`Slots.source_map_iff` compare the mapped propositions to
the mapped named assertions under any embedding of the adapted
source and any admitted model there. The Isabelle result uses a
positional extension of the common layout and alignment of its
reduct. Independently numbered signatures can require a fresh
[placement](lem-emitted.md#joint-models-and-signature-reducts).

### Pairing the rational reconstruction claims

[Tests 28 and 29](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2017-L2022)
bind the fractions −11/4 and 8/4. The latter has reduced coordinates
(2, 1). The [source checker](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Reconstruction.lean)
splits the actual let and compares the fraction constructor and the
function under the binder after inlining. It resolves the five
operations at their own schemes and installation jobs. The equality
test checks the two-method dictionary against the installed structural
equality. The signed input arguments and the right operand are checked
in the linked interpretation.

The [theorems](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Thms.lean)
derive the constructor equation on **all** integer pairs and the
identity of the left operand on **every** rational. In particular,
both named source claims hold. `Paired.read` checks the selected
output header and exact term. `Paired.observed` identifies the value
of the original closed fields with the source result.
`OpenPair.function_eq` interprets the separately decoded HOL4
expression on **all** choices of numerator, denominator and inverse of
zero. For input `x` and projection results `a, b`, `Native.criterion`
gives the following exact test.

| Denominator | Agreement with the source |
| --- | --- |
| Nonzero | `a = x * b` |
| Zero | `a * inverseOfZero = x` |

The intended projections always pass. The constant pair (0, 1)
always fails on these two inputs. The two HOL4 universal closures
are therefore false. Isabelle calls the two projections of
`quotient_of` directly. The [deep model laws](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Targets.lean)
require the usual carrier and symbol agreements at the used HOL4
instances or an Isabelle representation of the actual term.

The replay checks these six literal rows along with every other
native assertion, then links all ten unchanged inputs. The
resulting expression checks are interpreter runs of proof-producing functions with the success
types `Paired` and `OpenPair`. Lean does not reduce the entire
ten-file link in the kernel. Swapping the free functions or
substituting the other true statement fails. Association of the
exported fields and primitive tables with the external provers is
tested separately. These results do not certify the upstream compiler.

### Comparing discrete numerical observations

Of the unbounded numerical claims, the `paired` commands compare
153 equalities and 40 order tests in the complete imports, including both
[`integerOfString` claims][extra]. Together with the two reconstruction
claims this covers 195 of the 233 nonword rows on each target. The
other 38 use mathematical reals, including `integer_test29`.
The [table](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Arithmetic.lean)
gives the qualified ground instances for the signed and unsigned
unbounded arithmetic, binary numerals, conversions, byte lists,
rational powers and the two decimal equations. It uses Standard's
choices at zero and Isabelle's integer point for failed character
conversion. The native decimal entries interpret the two exported
functions. The linked source calls still evaluate the ordinary bodies.

[`Arithmetic.observe?`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Discrete.lean)
checks the precise named source job, theory, label, instance and
decoded expression. It compares **both operand values**, preserving
the distinct source types even where their carriers coincide.

- For equality, the checker verifies the structural equality dictionary.
  In `nat_test27` and `natural_test27` it follows the source guards
  and the native case split twice. `Steps.values` proves both reductions
  preserve the original values. Only the reached equality is compared.
- For order, `Dictionary.selected` gives the equation for every pair of
  arguments at the selected method. It uses the actual five-field
  dictionary and the scoped installation of the comparison functions.
  `Ordered.value` handles negation and Isabelle's reversal of the operands
  for greater-than and greater-or-equal.
- `Observation.observed` gives equality of the original Boolean values.
  The deep satisfaction theorems have the same used-instance and
  representation hypotheses as the reconstruction theorems. No
  premise asserts the truth of either proposition. A separate three-file
  test pairs a false equality and rejects its reversal. Changing a true
  strict comparison to a true non-strict comparison also fails.

This is agreement at the observed operands. Distinct computations with
the same values can match. It does not compare all intermediate steps,
prove arbitrary compiler rewrites or supply a model for unlisted native
functions. The full links and checks run in the Lean interpreter.

### Fixed-width assertions

All 136 fixed-width claims are in [Num][num]. The 29 arithmetic and
order assertions at each width and 78 conversion assertions give
118 equalities and 18 signed comparisons. Both native kernels prove
all 136 as printed. Including these gives 271 discrete equalities,
58 order comparisons, 38 real claims and two rational reconstructions
in each complete link. No additional projection substitutions are
needed. The regressions reject a width change, a change of sign, a
different conversion result and a strict comparison replaced by a
non-strict one.

[Fixed.operations](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Fixed.lean)
uses the arithmetic modulo the word size, unsigned division and
remainder, and signed order, extrema, absolute value and projection.
The word-to-word entries use the existing [signed casts][conversions].
For Isabelle the name `Word.ring_1_class.signed` occurs both at an
integer result and at each destination word width. The typed reader
requires the exact instance. The order check unfolds the two
ordinary reversed comparisons at each width on Isabelle. On HOL4
it checks the four installed methods.

Both [ordinary HOL4 power bodies][genpow] give 49 on base 7 and
exponent 2. They use structural equality through the linked class
dictionary. The [power observer](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Square/Thms.lean)
selects applications by type and shape, unfolds the actual method
and checks its guards. `Square.equation` specializes the named
polymorphic `gen_pow_aux` recovered from the installation chain.
`Square.run?` checks the retained equality at every visited
exponent and preserves the order of multiplication. It needs no
monoid or parity assumption. Isabelle uses the installed power.
The native table interprets both as modular exponentiation with
an unbounded natural exponent. The native scripts independently
prove the [HOL4 power equations](../../../tests/lem/library/numbers/Powers.sml).

The literal certificates interpret qualified operations on Lean
carriers. A HOL4 satisfaction theorem for a decoded operand
comparison requires standard carriers and agreement of the supplied
globals with the table at **each used instance** under each bound
environment. On Isabelle it requires the carrier bijections and
encoded slot values for that expression. A type tag, printer rule
or matching theorem name supplies none of these model laws.
The [HOL4 Cartesian word representation](logic-hol4.md#signed-casts-through-a-shared-primitive)
gives a bijection for the words and a coordinate law for signed
casts. The assertions do not establish all possible word operations
at every input, or certify Machine_word or Word.

### One model per target for the fixed-width claims

The full certificates expose `fixed`, `fixed_count` and `fixed_joint`
in both namespaces. The last theorem has **no hypotheses**. It
exhibits one model per target satisfying all 136 interpreted
assertions together. The tables below refer to those 136 claims.
The exact labels include [`int64_from_int_33_0`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2330),
which widens a 32-bit zero.

| Target | Qualified constants | Ground instances | Occurrences |
| --- | ---: | ---: | ---: |
| HOL4 | 35 | 53 | 1,916 |
| Isabelle/HOL | 25 | 46 | 1,884 |

**HOL4.** The
[Cartesian lowering](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Cartesian/Defs.lean)
handles the applications in these rows. Boolean equality on each
carrier uses the kernel equality through `Basic.eqT`. Every other
occurrence needs a declaration. `resolve?` checks the kernel name,
visibility and entire substituted type against the decoded term.
It uses `num$num`, `integer$int` and the actual saturated
Cartesian products with indices of sizes 32 and 64.
`Word.equiv` numbers the coordinates from the low bit.
Each `resolved_<label>` certifies the typing and lookups.
The optional file now includes all 102 principal types obtained
from `prim_mk_const`, including all 35 used here. Each auxiliary
theory records its own names, giving 112 entries with repeats.
Regenerate the older 35-name file before using `--schemes`
with the full paired replay. With that file the generated
`principal_<index>` theorems check the original type operators
and parameter indices against the
[joint signature](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Joint/Types.lean),
which uses the [Cartesian schemes](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Cartesian/Signature.lean).
Without the file the Lean checks still use these signatures.

- [`Resolved.source_iff`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Cartesian/Thms.lean)
  takes a successful typed source comparison on the same fields
  and a model in the Cartesian families. It requires bijections
  for the two scalar carriers and `Declaration.Law` for each
  used external instance. A law identifies the constant's
  denotation with the table entry transported through the
  bijections, including function arguments and results. This
  leaves 49 external instances. Equality follows by injectivity.
- [`widen_iff` and `narrow_iff`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Cartesian/Laws.lean)
  reduce the two `sw2sw` laws to HOL4's output-bit condition.
  Copy the source bit at the same index when present. Above
  the source width, copy its sign bit.
- The same header characterizes the laws for all eight ordinary
  HOL4 functions at the two widths. `PowerLaw` raises the
  unsigned reading to an unbounded natural exponent before
  reduction. `AbsLaw` reduces the magnitude of the signed
  reading. `MagnitudeLaw` converts the magnitude of the integer
  input and restores its sign in the word. The corresponding
  [HOL4 computations](../../../tests/lem/library/numbers/Powers.sml)
  prove equations in terms of `w2n`, `w2i`, `n2w` and `i2w`.
  The Lean equivalences use the specified bit and scalar
  representations. They do not import the HOL4 proofs.
- `Cartesian.models` proves joint consistency for **all** resolved
  reads. Distinct source shapes remain distinct at the HOL4 types.
  The reader's unique resolution therefore fixes the value at a
  name and substituted type. The interpretation needs no default
  value at any used instance. A test refutes the well-typed
  signed comparison `0 < -1` in the same model as any batch of
  true claims. Other tests reject an unsigned cast, a wrong
  width and a signature missing its declarations.
- `Cartesian.extend_joint_iff` characterizes when such a model
  can preserve a given interpretation on a parent signature.
  Each used declaration already visible there must satisfy its
  law at the used ground instances. This is also sufficient.
  The model keeps **every** parent declaration at **all**
  substitutions and assigns the other declarations coherently.
  `extend_iff` gives the same criterion for alignment of any
  indexed collection of resolved terms, including false ones.
  Truth of a few samples alone need not imply alignment.

**Isabelle/HOL.** [`Slots.used`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Models.lean)
collects the actual occurrences. `slot_iff` proves that two use
the same slot exactly when the qualified name and monotype agree.
`Slots.source_iff` requires a comparison, membership of its
fields in the batch and one representation in the shared
room. This representation fixes the carrier bijections and
encoded constants at the used slots. `Slots.joint` supplies a
witness. The additional `discrete_joint` theorem includes all
329 discrete assertions in a single room. The discrete
[positive digit](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Num.thy)
carrier uses `Arithmetic.digit`, a bijection with the positive
naturals. Code zero denotes one. The constructor equations recover
doubling and doubling plus one at every input.

`Cartesian.shared_sources` and `Slots.shared_sources` each
exhibit one model in which every compared proposition holds
exactly when its checked source body evaluates to true in
the world at its declaration. This includes false propositions.
The HOL4 result takes scalar bijections and covers every resolved
read. The Isabelle result takes a list of fields and covers each
comparison on a row in that list. Neither requires the truth of
any assertion. Both use the named source lookup and the typed
operand comparison described above.

These are models of the signatures used in the observations.
The Isabelle slots specialize the printed polymorphic constants.
Their interpretations and the HOL4 instance laws are explicit
conditions on any other model. No result identifies either
witness with a model of an entire external prover installation.
The standalone kernel proofs concern literal readbacks. The
external association with sources, native proofs, declarations
and binary exports remains a separate, hash-checked replay.
Acceptance of the two full source links still runs in the interpreter.

### Comparing mathematical real observations

[Reals.Thms](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Reals/Thms.lean)
adds 38 rows per prover. This brings paired coverage to all 233
nonword claims from the two modules.
The [four power claims](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2028-L2031)
include a natural exponent and both signs of the base at negative
exponents. Their left operands give 49, 1/8, −1/8 and 1/4.

- `Binding.eq` requires the actual primitive, scheme, installation job,
  prover and presence of a certified real supply. It identifies each
  of the thirteen operations on the mathematical real carrier.
- `inspect_valid` follows the typed term, including ordinary function
  bodies and product projections. A successful observation of a real
  is a rational with its exact embedding in ℝ, or the symbolic square
  root of an integer. The rational calculations use the field embedding,
  order reflection and the floor and ceiling laws. An unsupported or
  missing operand conveys no value. No execution of Lean's ℝ operations
  is needed.
- `integerRoot_eq` proves the integer equation for either profile on
  every input. On −5 the linked HOL4 choice gives 0 and Isabelle gives
  −3. On 5 both give 2. The original `integerSqrt` source body is
  unfolded, as are the ordinary fraction, predecessor, absolute value
  and extremum bodies.
- [`Reals.power?`](../../../Silmaril/Logic/Lem/Library/Numbers/Emitted/Reals/Power.lean)
  locates the signed recursion in the actual installation chain. Its
  final symbol must be the public `Num.realPowInteger`. The checker
  recompiles the retained [source body](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1686-L1699)
  in the preceding world. `Site.solution` uses uniqueness of the
  signed recursion and preservation of its initial value and two
  methods along the intervening extensions. The initial value must
  resolve to 1. The two methods must reduce to the installed
  `Num.realMult` and `Num.realDiv` at their original schemes.
  `Power.eq` and `Power.native_eq` give agreement on **all** real
  bases and integer exponents. `Power.inputs` supplies this proven
  operation when interpreting the claims. The source `realPowNat`
  body is expanded, including its conversion of the exponent.
- `Reals.observe?` requires the same nonconstant predicate, including
  both operands and any negation, from the two independent readings.
  The source check verifies the selected equality or interprets the
  actual order method. `Observation.observed` and the two deep model
  theorems relate the real semantics of the original native expression
  to the linked assertion, with the same model hypotheses as above.

The test rejects exchanging the multiplication and division methods,
substituting a different true power claim, exchanging strict and
non-strict order, and substituting a ceiling claim for a floor claim. No result identifies a
general real number with a rational. The mathematical carrier is
unchanged throughout.

[afp]: https://www.isa-afp.org/release/afp-Word_Lib-2026-10-26.tar.gz
[lemhol]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/hol-lib/lemScript.sml#L275-L280
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[num]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem
[order32]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L788-L846
[order64]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L981-L1039
[conversions]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2226-L2328
[genpow]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L366-L381
[ratpow]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1505-L1520
[realpow]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1686-L1703
[extra]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num_extra.lem
[nat]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/num/theories/arithmeticScript.sml
[int]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/integer/integerScript.sml
[word]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml
[intword]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/integer/integer_wordScript.sml
[ascii]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/ASCIInumbersScript.sml
[digits]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/numposrepScript.sml
[idiv]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Euclidean_Rings.thy
[iword]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Library/Word.thy
[tests]: ../../../Silmaril/Logic/Lem/Library/Numbers/Tests.lean

[frac]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/rational/fracScript.sml
[rat]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/rational/ratScript.sml
[real]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/real/realScript.sml
[floor]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/real/intrealScript.sml
[irat]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Rat.thy
[irings]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Rings.thy
[ifields]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/Fields.thy
[iroot]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/NthRoot.thy
[roots]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Examples.lean
[fractions]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Fractions.lean
[failwith]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L67-L69
