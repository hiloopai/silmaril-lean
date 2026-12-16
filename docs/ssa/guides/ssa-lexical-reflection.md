# Reflection for lexical SSA

**Neel Krishnaswami** asks in *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §5 point 3, whether λ_lab proves more equations between
translated regions than the lexical rules prove directly. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. The independent rules
present the two-effect reading of **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
Figures 14–20. See the [rule comparison](../ssa-v2/comparisons/lexical.md).

**The two region theories coincide on lexical SSA.** The new Silmaril
proof [`region_iff_inherited`][api] gives
`RegionEq r s ↔ Rgn.Eqv r s` for any two `IsPaper` regions at the same
signature, input context and ordered list of exits. Use `reflect` to
turn a proof in the inherited theory into an independent derivation.
Mutual recursion, divergence, empty interfaces and arbitrary pure and
effectful instructions are allowed.

The restriction is exactly that the *expressions* of both endpoints
contain no iteration. SSA loops live in recursive blocks. The port also
allows loops inside expressions. [`region_iff`][api] includes both
syntax checks explicitly. [`Examples.outside_paper`][examples] shows
why they matter even for a loop that returns immediately.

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

## Recovering the region

1. [`tr_singleton`, `D_singleton`][singleton] present the fix for
   one label at its bare parameter type. The decoded code inspects the
   entry tag. An external jump returns immediately. A local jump
   starts the loop on the parameter, with no empty summand in the state.
2. [`packed_route`, `quote_unary`][round] split a tag back into a
   local jump or a packed external exit. CFG η reconnects the loop
   body to the entry. Induction gives the round trip for regions with
   singleton groups. [`quote_tr`][round] uses the already proved
   `unary_eq` and forward soundness to cover arbitrary groups.
3. [`recover`][recover] quotes decoded code and dispatches its result
   to the original exits. [`recover_congr`, `recover_tr`][round]
   transport any λ_lab equation and undo translation in `RegionEq`.
   Chaining the two round trips with the transported equation proves
   [`reflect`][api].

[`recover_eq_readback`][api] identifies this construction with
Krishnaswami's structural readback. `readback_iff_lab` and
`readback_tr` discharge both obligations of
[`LexEquations.reflection_iff`][criterion]. No additional region
primitive is required. In particular [`group_codiag`][consequences]
derives simultaneous codiagonal from a theory whose codiagonal
generator is unary.

[`region_iff_lower`][consequences] lets a client reason about the
structured λ_iter code. `region_iff_interp` and `region_iff_freyd`
transfer Krishnaswami's completeness results for all small indexed
and unindexed Elgot Freyd models. The proof of reflection itself is
syntactic. It requires no comparison of model categories.

The result concerns the **region** judgment of (E3) under §2.1,
with value variables and two effects. Quoting an expression equation
produces a *region* derivation. A separate [action-tree
proof](ssa-expression-reflection.md) establishes conservativity for
standalone expressions at both the paper and pure bounds. Neither
result decides equality or generalizes the effect system.

## Public client

```lean
import Silmaril.SSA.LexicalReflection.Thms
open SSA SSA.LexEquations SSA.LexicalReflection

example {S : Sig} {Γ L : Ctx S} {r s : Rgn S Γ L}
    (hr : IsPaper r) (hs : IsPaper s) (h : LEqv r.tr s.tr) : RegionEq r s :=
  reflect hr hs h

example {S : Sig} {Γ L : Ctx S} {u v : Reg S Γ (lty L)} (h : LEqv u v) :
    RegionEq (readback u) (readback v) :=
  readback_iff_lab.mpr h
```

[Examples][examples] include a two-label cycle with no exits and an
effectful instruction returning to the older of two equally typed exits.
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
[singleton]: ../../../Silmaril/SSA/LexicalReflection/Singleton/Thms.lean
[round]: ../../../Silmaril/SSA/LexicalReflection/RoundTrip/Thms.lean
[recover]: ../../../Silmaril/SSA/LexicalReflection/RoundTrip/Defs.lean
[criterion]: ../../../Silmaril/SSA/LexEquations/Reflection/Thms.lean
[consequences]: ../../../Silmaril/SSA/LexicalReflection/Consequences/Thms.lean
