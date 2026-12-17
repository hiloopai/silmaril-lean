# Does §4.8 follow from the standard heap axioms?

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
[HavocAllocation](../../../../Silmaril/SSA/HavocAllocation/Thms.lean)
adds the proofs below without changing the calculus.

**Allocation satisfies both laws for arbitrarily large precise heap
parts.** In the smaller Lean table the [exact inner cutoff](havoc-depth.md)
is one incoming cell for each private response equation. A single
outer derivation on unbounded inputs remains open. Two ways of
trying to decide that question have sharp limits. Opening the fresh
name makes the test false for every predicate admitting a nonempty
heap. Keeping it private gives a test that every interpretation of
the full outer law table on the standard model must validate.

## What the pin asserts

| Location in `notes/concurrent` | Claim and proof status |
| --- | --- |
| `equations.md` §§4.0–4.1, 4.8 (especially lines 759–790) | Exchange and absorption are **rules**. Both endpoints need partial typings at the same input. The reset predicate is precise and the input supplies it separately from the action precondition with a ghost argument. Only exchange excludes freeing. Allocation has precondition emp and ghost argument unit. |
| `model.md` §5.2, I5 and I9, lines 253–283 | I5 asks for validity of the rules. Locality of actions is used to justify them. |
| `theorems.md` L1, lines 531–537 and `proofs-laws.md` L1 | The claim is semantic, at each part of the type. [Motion.standard_commute and standard_past](../../../../Silmaril/SSA/ContextsComparison/Motion/Thms.lean) prove typed and open-pool equality for allocation with the stated guard, precision and valid endpoints. |

The rules have no “derived” or conjectural status in §4.8.
[CLaw](../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
delegates them to the signature. Neither has a constructor in
[Std.ax](../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean).
[ActionRules.Laws](../../../../Silmaril/SSA/ContextsComparison/ActionRules/Defs.lean)
supplies the two rules explicitly. Their elimination from this extension
is a further question. The pin makes no claim that the remaining
constructors suffice.

## One equation for both placements

Write `X` for exhaling `Q`, `I` for inhaling `Q`, `H = X I` for havoc,
`A` for allocation of `w`, and `k x` for returning its address.
Predicates and terms are weakened under binders.

In [the original derivations](../../../../Silmaril/SSA/HavocAllocation/Binder/Thms.lean),
fix either flag, a precise `Q` and the value term `w`.
**`removal_test_iff`** reduces both laws to

```text
X (x ← A) I (k x)  =  (x ← A) X I (k x).
```

The input is exactly `liftA Q`. At exit, the heap must split as
`Q ∗ (x ↦ w)`. The test is equivalent to exchange `H A r = A H r`
and absorption `H A H r = A H r` for every concurrent remainder
`F` and suffix `r` partially typed at this split postcondition
with `F`. This suffix typing is an additional premise beyond §4.1's endpoint
convention. The equivalence follows by exchanging the inhale with
allocation, framing and substituting the suffix, and using idempotence.
Conversely, specialize exchange to the return with empty remainder.
No step uses a size bound or a thread formula.

## Why the binder matters

`havoc_new` moves fresh-name generation through the reset.
`expand` and `placements_iff` leave a common `new x` around the bodies
below. `response_test_iff` characterizes each law separately using these
private terms. Here `C` inhales the cell at `x`.

| Placement | Body under `new x` |
| --- | --- |
| `.before` | `H C (k x)` |
| `.both` | `H C H (k x)` |
| `.after` | `C H (k x)` |

[**open_iff**](../../../../Silmaril/SSA/HavocAllocation/Open/Thms.lean)
characterizes the premise of `CDer.congNew`. With the guard `x # Γ`,
either of the first two bodies is derivably equal to the last exactly
when `Q` entails emp. This includes unsatisfiable predicates.

For a heap in `Q` with a key `y`, take `x` outside the support of
both the environment and the heap. Once `x` is in the comparison
context, a frame can claim both `x` and `y`. It fits just after the
first exhale of either leading reset. The last program always owns
`y` or `x`, by precision. [The proof](../../../../Silmaril/Proofs/SSA/HavocAllocation/Probe.lean)
uses the original `Pool.ShowsLe` relation and soundness at both
flags. The same argument cannot name the private address in advance.

## Limits of a countermodel

* [`all_outer` and `all_outer_new`](../../../../Silmaril/SSA/HavocAllocation/Models/Thms.lean)
  quantify over **every** `EqSem (thr A)` satisfying the pinned outer
  laws. Each input part fits some [finite derivation](havoc-derivations.md#unbounded-precise-parts).
  Interpret that derivation with standard typed equality at the inner
  flag for effect transfer. The chosen outer interpretation need only
  satisfy the outer laws. Pointwise validity follows on the whole input.
* [`finite_laws` and `bounded_contexts`](../../../../Silmaril/SSA/HavocAllocation/Finite/Thms.lean)
  prove a stronger necessary condition for **one derivation**. There
  is one finite list of typed law instances sufficient for its meaning
  in any pair of equality interpretations, simultaneously at all inputs.
  The induction combines lists at equational premises. Standard
  soundness handles typings, including the auxiliary typing predicate
  of `CDer.law`. The supports of the value environments of the listed
  instances have a common bound. Their heap sizes need not be bounded.

A refutation could therefore vary the interpretation with the context
bound, validate all typed law instances up to each bound, and separate
the **same** private equation each time. We have no such family or
single unrestricted derivation. The [finite result](havoc-derivations.md#allocation-and-changes-of-footprint)
still applies to at most one incoming cell at either flag and to any
uniform bound when thread laws are allowed. The refill is unrestricted.

## Reproduce

The [public client](../../../../Silmaril/SSA/HavocAllocation/Tests.lean)
compares the private and exposed terms on precise chains of every
positive length, and shows how to use the two proof criteria.

```lean
module
import Silmaril.SSA.HavocAllocation.Thms

#check SSA.HavocAllocation.removal_test_iff
#check SSA.HavocAllocation.response_test_iff
#check SSA.HavocAllocation.open_iff
#check SSA.HavocAllocation.all_outer_new
#check SSA.HavocAllocation.finite_laws
#check SSA.HavocAllocation.bounded_contexts
```

```sh
lake build --wfail +Silmaril.SSA.HavocAllocation.Tests
lake env leanchecker --fresh Silmaril.SSA.HavocAllocation.Tests
```
