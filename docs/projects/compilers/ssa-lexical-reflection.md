# Reflection for lexical SSA

**Neel Krishnaswami** asks in *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §5 point 3, whether λ_lab proves more equations between
translated regions than the lexical rules prove directly. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. The independent rules
present the two-effect reading of **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
Figures 14–20. See the [rule comparison](ssa-v2/comparisons/lexical.md).

**One exit and one label per recursive group suffice.** The new
`unary_reflection_iff` reduces the general converse to this case for
each fixed signature and input context. Arbitrary nesting, effectful
instructions and divergence are still allowed. This reduction alone
leaves the converse open.

## Derivation in the original rules

Names below are in [`SSA.LexicalReflection`][api]. The target judgment
throughout is `SSA.LexEquations.RegionEq`. All intermediate regions have
iteration-free expressions. No new inference rule is used.

| Result | How it works |
|---|---|
| [`lsubst_comp`][subst] | Syntactic equality for composition of parameterized label images. Value changes lift under the parameter. Local labels are forwarded unchanged under a recursive group. |
| [`region_lren`, `region_lsubst`][closure] | Rename labels throughout a proof, including the uniformity premise. Represent a substitution by a nonrecursive group using `sletWh_eq`. CFG η, local β and [dead-group removal][dead] identify the resulting region with the syntactic substitution. Pointwise equality of images suffices. |
| [`packWhere_eq`, `unary_eq`, `unary_shape`][packing] | Use CFG dinaturality with tag injections in one direction and the original blocks selected by a case tree in the other. `dispatch_tag` reduces each inverse component. Iterate structurally over the region. |
| [`unpack_pack`, `pack_reflects`, `unary_reflection_iff`][packing] | Pack all exits into a singleton sum, including the empty base. Unpack by dispatching to forwarding branches. The left inverse transfers paper proofs back to the original exits. |

The tag is `(lty K).erase`. A newer label uses the right injection.
An older one keeps its tag in the left summand. Equal argument types
do not identify labels. Empty groups can use an empty tag and the
port’s abort encoding. These transformations make no code-size or
operational cost claim.

## Quoting λ_iter

[`quote`][quote] turns any λ_iter computation of type `A` into a
paper region with one exit of type `A`. It sequences computations
by substituting a continuation at that exit. Iteration becomes a
where with one label. A left result returns and a right result recurs.

* [`quote_pure`, `quote_bind`, `quote_subst`][expressions] reduce
  the quotation of values to returns, recover direct binding of
  iteration-free expressions, and commute quotation with value substitution.
* [`loop_uniform`][feedback] derives a pure change of state from
  lexical uniformity. [`quote_uniform`][iteration] translates the
  commuting premise by changing the input on one side and redirecting
  feedback on the other. The state map is still a pure expression.
* [`quote_eqv`][preservation] takes **any** λ_iter equation to
  `RegionEq` by induction, including nested uses of uniformity.
  The derivation uses the singleton codiagonal rule and derives
  naturality from substitution through the where.

Preservation leaves a round trip to check. For an original region
`r`, one must recover the same exit and argument from `quote r.tr.D`
in the independent paper theory.

## Public client

```lean
import Silmaril.SSA.LexicalReflection.Thms
open SSA SSA.LexEquations SSA.LexicalReflection

example {S : Sig} {Γ L : Ctx S} (r : Rgn S Γ L) (h : IsPaper r) :
    Unary (unary r) ∧ RegionEq (unary r) r :=
  ⟨unary_shape r, unary_eq r h⟩
```

[Examples][examples] include a two-label cycle with no exits.
From the public repository root run

```bash
lake build --wfail +Silmaril.SSA.LexicalReflection.Examples
find Silmaril/{,Proofs/}SSA/LexicalReflection -name '*.lean' |
  sed 's/\.lean$//;s|/|.|g' |
  lake env xargs -I@ env SILMARIL_REPLAY_MODULE=@ lean tools/compiler-explorer/Replay.lean
```

[api]: ../../../Silmaril/SSA/LexicalReflection/Thms.lean
[subst]: ../../../Silmaril/SSA/LexicalReflection/Substitution/Thms.lean
[closure]: ../../../Silmaril/SSA/LexicalReflection/Closure/Thms.lean
[packing]: ../../../Silmaril/SSA/LexicalReflection/Packing/Thms.lean
[dead]: ../../../Silmaril/SSA/LexicalComparison/Paper/Thms.lean
[examples]: ../../../Silmaril/SSA/LexicalReflection/Examples.lean
[quote]: ../../../Silmaril/SSA/LexicalReflection/Quotation/Defs.lean
[expressions]: ../../../Silmaril/SSA/LexicalReflection/Expressions/Thms.lean
[feedback]: ../../../Silmaril/SSA/LexicalReflection/Feedback/Thms.lean
[iteration]: ../../../Silmaril/SSA/LexicalReflection/Iteration/Thms.lean
[preservation]: ../../../Silmaril/SSA/LexicalReflection/Preservation/Thms.lean
