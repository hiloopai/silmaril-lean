# Base S2 and S7 · Recovering a comparison with a different producer

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§3.10, 4.8, 4.10, 6.1,
`notes/lab-assertions-theory.md` §§1.3, 8.3 and
`lean/SSA/Ref/Sound.lean`.

**The original equation can survive even when the replacement
inference must fail.** The new proofs give an exact test for keeping
the last inference, and a way to bypass it for live names. All
derivations are in the base system with `Std.specs`, empty equation
table and `HeapTypicality.effects`.

| Claim | [Public API in `SSA.BasePreservation.Generation`][api] |
| --- | --- |
| S7, `new-inhale` at the head | **Right to left.** From empty-heap location inhale, [`head`][head] types generation with the same mode, exit and grade and gives the equation. All rules are allowed. **Left to right fails.** `Test.reverse` types generation totally with nonblocking and excludes every typing of the inhale at that exit. |
| S2, preservation of the last inference | [`last_subst_iff`][last] assumes ordinary transport of both caller typings. Any final replacement is possible **iff** the original producer admits a total nonblocking typing at the stronger exit. The two terms determine the hidden input, output and producer even if the frame or effects can be changed. |
| S2, preservation of the equation | [`tracked`, `substitute`][replace] use a changed producer. `tracked` returns a proof reusable inside [larger derivations](base-live-names.md). `substitute` can use a single retyping of the changed term in the target and an unrestricted right endpoint. |
| Can the caller use parameters absent from the producer? | [`call`, `call_interface`, `call_body`][call] eliminate instances of [parameterized replacement](base-parameters.md) under the conditions below. `Test.parallel` uses the added parameter in one thread. `Test.no_last` excludes **every** final replacement at **any** one-address caller of that producer. |

## Two ways to change a producer

1. [`Generate`][defs] turns selected location inhales of `emp` into
   `new`. It traverses the receiving side of a stoup binding,
   value bindings, branches, nonallocating heap actions, and ghost
   binders. Unchanged subterms can contain any syntax. The
   [proof of congruence][recode] includes both paired totality
   rules. The relation does not descend into an allocation, label
   or parallel node. Ordinary base action congruence lacks an
   allocation freshness premise. Base [parallel congruence fails](base-par-beta.md).
2. [`interface`][call] accepts **any** proved producer equation.
   Give a label typing for the actual continuation at an exit
   broad enough for the new producer and with the caller’s frame.
   All proofs can use active read-only invariance. For a
   parameterized call, `call_interface` uses a substitution-stable
   producer equation and certificate. `call_body` builds the
   statement typing too if the body typing can be reindexed.

For the first method, `Generate.convert` requires a proof without
`roInv` and retains the exact grade. Effect transfer and nested
replacement are allowed. `Generate.producer` needs only a total
typing at the old fresh exit, at **any** grade and without `roInv`,
when the changed syntax is `Standard.HeapCode`. Use `tracked`
if the left endpoint admits a proof without `roInv` and the right
has a `Live.Tracked` proof. For `call`, check the left endpoint
without `roInv` in the caller context.

**Unrestricted S2 remains open.** At the [remaining live site](base-live-names.md),
`obstruction` excludes every certified `Generate` alternative if
there is a left endpoint proof without invariance. Neither agreement
of denotations alone nor the two caller typings alone supply the
intermediate label typing used by the second method.

## Public client

[The test][test] reuses the closed producer that inhales a location,
allocates and frees a temporary cell, then returns the location.
The caller returns the produced and supplied addresses in order.
No equation is applied inside either thread.

```lean
import Silmaril.SSA.BasePreservation.Generation.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Addr Site Proven)
open SSA.BasePreservation.Generation (Generate)

example :
    let j := ((Generation.Test.call ℕ).site .none .none).equation
    Proven j ∧ ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace j :=
  ⟨Generation.Test.parallel, Generation.Test.no_last _⟩

example (s : Site ℕ) (b : RTm (SSA.Std.model ℕ) s.Γ (.arr s.A) .reg)
    (g : Generate s.c b) (hb : Standard.HeapCode b)
    (hc : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv s.produce)
    (hl : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv s.left)
    (hr : Live.Tracked s.right) : Proven (wk Addr s.equation) :=
  (Generation.tracked s g (g.producer hb hc) hl hr).weaken Addr

#check Generation.head
#check Generation.Test.reverse (N := ℕ)
#check Generation.call_body
#check Generation.last_subst_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.Generation.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/Generation/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/Generation/Defs.lean
[head]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Head.lean
[last]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Last.lean
[recode]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Recode.lean
[replace]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Replacement.lean
[call]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Caller.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Generation/Test.lean
