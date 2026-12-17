# Which threaded SSA equations preserve typing?

**Neel Krishnaswami** designed the calculus and wrote the original notes,
definitions and proofs in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[scholarly sources](ssa-krishnaswami.md#sources-cited-by-the-development).
This audit concerns `notes/concurrent/theorems.md` §6.1 (S7 and S11),
`proofs-syntax.md`, `syntax.md` §3 and `equations.md` §4 in that directory.
The port and rules are unchanged. The table and the
[`SSA.ThreadS7` theorems][api] are new Silmaril work.

**Typing is directional.** Postponing detach preserves the original
grade in both modes on the standard heap with the inversion rules.
Moving it before the join that supplies its handle can lose *every*
typing. Even deleting a fork or a whole-lock round trip can fail.
For λ_lab programs embedded in the same calculus there are much
stronger results in both directions.

## How to read the tests

Fix the signature, interpretation, specifications, effect algebra, axiom
family, context, exit refinement `L` and incoming assertion `P`. For
each schema keep its side conditions. Given **only** a typing of its
left endpoint, can one derive the right at the same mode and grade?
Reverse the test for the second column. At a label the grade is part of
the incoming refinement `M`, including its component predicates.
The order of operands is the order in the public Lean constructor.

The pinned S7 question is the **partial safety** part of this test.
For a region, finding any partial output grade suffices to discharge
the missing typing premise. A failure confined to total mode or to
the original grade leaves that weaker question intact. See
[the release checklist][checklist] for the scope of the printed claims.

| Mark | Meaning |
|---|---|
| D | All pinned `CDer` rules, both modes, exact input effect or full entry refinement. |
| N | Same guarantee with `CDerOn … CRule.NoRoInv` on **both** sides. This excludes `roInv`, `eqEffectReg` and `eqEffectLab`. |
| N→D | The source uses N. The target may use D, including effect transfer. |
| E | `CRule.NoEqEffect`, which still allows `roInv`. E→D relaxes the target selection. |
| F | A **total** source, hence also a partial source by forgetting. The target fails for both modes at every grade, even with D. |
| ? | No one-sided result reported here for that scope, in either mode unless specified. The mark makes no impossibility claim. |

Outside the standard heap, use any pinned `ThrModel`, `Specs`, `CEffAlg`
and `CAx` with the stated hypotheses. Names form an infinite type with
decidable equality. **Heap** means `Std.model`, `thr`, `specs`, `eff`,
`ax`. The detach delay proof also allows arbitrary specifications and
axioms on that model. An example parameterized by an environment
requires the context to be inhabited. *Live* means
`∃ γ, (P.sat γ).Nonempty`. If this fails, bottom, consequence and
sub-effect type any region in either mode at any grade.

Read `Fx.one` as all of read-only, deterministic and nonblocking,
`detNb` as the last two, `nbOnly` as nonblocking, and `none` as no
promise. `Fx.both` intersects promises. `a.le b` means that every
promise of `b` holds in `a`. The [standard effect table][effect]
interprets composition, parallel combination and choice by intersection.
A grade does not itself certify totality. The pinned algebra assumptions
used below are `WkBound` (bound by a weakened effect with the same
guarantees), `LeEnv` (order depends on the precondition through its
inhabited environments), and `ThreadCongr` (congruence of generators).
[Std.MetaBeta][stdbeta] and [Std.MetaRewrite][stdrewrite] supply all three.
`closed` means `CLaw.SubstClosed`, supplied here by
`CLaw.substClosed Std.ax_substClosed`.

### Existing results that cover whole classes

* In **embedded λ_lab** on the heap, apply
  [`Allocating.rewrite_heap`, `rewrite_heap_lab`][alloc] in partial mode
  to a `ConcurrentSyntax.BasicEq` derivation, or
  [`Terminating.same_reg`, `same_lab`][total] in total mode to full
  `LEqv` ([#12652](https://github.com/hiloopai/silmaril-lean/pull/12652)).
  Use symmetry for the other direction. Both take **one** unrestricted
  typing and preserve its exact promises. They allow restrictive exits,
  loops and allocation. Basic equality omits pure uniformity. These
  results include the embedded β, η, fix β, naturality and diagonal cases.
  A threaded continuation containing a ghost check need not be embedded.
* Krishnaswami's [S6 inversion][rules] supplies the generating tree
  under N. Its structural nodes matter. In particular, existential
  witnesses can introduce names before a fresh binder. A construction
  from a common body under two binders does not invert an arbitrary
  typing of one composite.
* For an **inner region law** with one endpoint typed, use
  `inner_right_iff` or `inner_left_iff`. Fix the desired output
  mode. Existence of *any* D typing of the other side in that mode
  is equivalent to derivability at the original grade. The source
  mode can differ. This reduces each inner D grade test to a mode
  test. It does not supply the missing typing. In the N→D proofs
  we first **construct** a typing, derive the equation at flag
  `false` with both partial typings, and only then transfer effects.
  The outer flag has no such transfer rule.

The index below partitions the constructors of three inductive types.
Names in the first column are constructors of the type in the heading.
Unqualified new theorem names are in `SSA.ThreadS7`. `CDerOn` names
refer to Krishnaswami's declarations in `SSA.Ref`. A conditional
positive result leaves the test outside its hypotheses open unless
an explicit negative is also given.

## CDer

### Direct equations on arbitrary threaded terms

| Constructor | Left to right | Right to left |
|---|---|---|
| `andBeta1`, `andBeta2` | N, `CDerOn.and_beta1`, `and_beta2` | D, `and_beta1_expand`, `and_beta2_expand`. The discarded component is arbitrary. |
| `andEta` | D, `ConcurrentSyntax.product_eta` | D by the two projections and pairing, also `CDerOn.and_eta_inv` for selections admitting those three rules. |
| `topEta` | D | D. `top_any` types either side without a source premise. |
| `arrEta` | N→D, `arrow_contract`, including an impossible domain | E→D, `arrow_expand`, without assuming that the algebra represents every predicate triple. |
| `arrBeta` | N→D, `arrow_beta` with `WkBound`. `CDerOn.arr_beta` retains the selection and returns a possibly different effect implying the requested predicates. | F, `binder_expansions_fail` |
| `letBeta` | N, `CDerOn.let_beta` | F, `binder_expansions_fail` |
| `prodBeta` | N, `CDerOn.prod_beta` | F, `pair_expansions_fail` identifies the substituted right sides of β and η. |
| `prodEta` | N with `ThreadCongr`, `CDerOn.prod_eta` | F, `pair_expansions_fail` |
| `sumBetaL`, `sumBetaR` | N, `CDerOn.sum_beta_l`, `sum_beta_r` | F for each injection, `binder_expansions_fail` |
| `sumEta` | F, `split_contraction_fails` | F, `split_expansion_fails` |
| `zeroEta` | D | D. Given a pure term of type zero, `CDerOn.zero_eta` types every region at every effect. |
| `stoupBetaLab`, `stoupBetaReg` | N→D with closure, `CDerOn.slet_beta_lab`, `slet_beta`. F without restrictions on the heap by [`StoupRead.Standard.failures`][stoup] followed by the corresponding stoup-let introduction. | ? outside the embedded results |
| `rewrite` | F for equality just on live environments, `split_contraction_fails` | F by exchanging values. E in **both** directions for equality in every environment and `ThreadCongr`, `CDerOn.rewrite_typing`. |
| `fixBeta` | N→D with closure, `fix_beta`, including measured total feedback | ? outside the embedded results |
| `fixNat`, `fixDiag` | ? outside the embedded results | ? outside the embedded results |
| `fixUnique` | Conditional uniqueness rule. See below. | Same premises. No general transport of total mode. |
| `ghostAssnInhale`, `ghostAssnExhale`, `ghostAssnObserve` | D | D. Pointwise equal satisfaction sets give identical assertions by `Assn.ext`, so even the rule selection is unchanged. |
| `law` | See CLaw below | See CLaw below |

Proof entry points in the port are [MetaBeta][beta], [MetaBetaLab][betalab],
[MetaInv][inv], [MetaLawWeaken][weaken], [MetaEta][eta],
[MetaEtaVal][etaval] and [MetaRewrite][rewrite]. Earlier partial
counterexamples, full label product η and compatible loop constructions
are in [ConcurrentSyntax][syntax].

* `dead_total` gives any label a total typing with impossible entries,
  even a feedback label. The projection expansions use it only for the
  ignored component. For live feedback, `fix_beta` keeps the well-founded
  decrease of a `fixTotal` derivation when substituting the recursive block.
* `agree T u v` observes either of two values. `agree_total` types it
  at `seq observe one` on every input when the values agree globally.
  `agree_requires` derives global agreement from **one** live input.
  `agree_subst` explains how specialization removes the obstruction.
  In the contraction test for sum η the selected branch meets the global
  test, the other branch has impossible input, and the source grade is
  `join (seq observe one) one`. This construction relies on the pin's
  global checks. See the [later changes][syntax].
* `ConcurrentSyntax.fix_natural` uses closure, a partial entry typing
  and N partial typings of the intermediate map and body at compatible
  interfaces. `fix_diagonal` requires the same feedback invariant in
  both slots. These construct equations from components.
  `CDer.fixUnique` requires an equivariant well-founded order, partial
  entry and decreasing body typings, and the candidate's unfolding
  **equation** at `M.ex`. The candidate is already present in that
  premise. It is not a free one-endpoint schema.

### Other constructors

These rows identify the remaining [CDer rules][der]. A typing
constructor has no pair of endpoints. A congruence takes premise
equations at the indicated interfaces. Neither is a fresh redex
schema to test in two directions.

| Constructors | Role in the audit |
|---|---|
| `stoup`, `fst`, `snd`, `pair`, `top`, `lam`, `sletLab`, `fix`, `fixTotal` | Label introduction and elimination. Partial invariant or total well-founded decrease at feedback. |
| `forgetLab`, `subLab`, `narrowLab`, `meet`, `frameLab`, `exLab` | Structural label typing. |
| `app`, `let_`, `letpair`, `case`, `abort`, `sletReg` | Region formers, including the exit-effect bound at a jump. |
| `conseq`, `narrowReg`, `or`, `bot`, `frameReg`, `exReg`, `forgetReg` | Structural region typing. Forgetting goes only from total to partial. |
| `op`, `opFresh`, `inhale`, `inhaleTotal`, `exhale`, `observe`, `new` | Action and ghost typing. Global availability is special to total inhale. |
| `fork`, `forkTotal`, `join`, `joinTotal`, `detach`, `newlock`, `acquire`, `acquire1`, `release`, `destroy` | Thread and lock typing. See the outer table for mode and ownership tests. |
| `subEffectReg`, `thenReg`, `thenLab`, `roInv`, `eqEffectReg`, `eqEffectLab` | Bound weakening, sequencing, read-only invariance and inner transfer. |
| `reflReg`, `symmReg`, `transReg`, `eqConseq`, `eqNarrowReg`, `eqOr`, `eqEx`, `eqBot`, `eqFrameReg`, `effReg` | Structural region equality. Symmetry of equality leaves the one-sided typing tests separate. |
| `reflLab`, `symmLab`, `transLab`, `eqSubLab`, `eqNarrowLab`, `eqFrameLab`, `effLab` | Structural label equality. |
| `congFst`, `congSnd`, `congPair`, `congLam`, `congFix`, `congSletLab` | Label congruences. |
| `congApp`, `congLet`, `congLetpair`, `congOp`, `congOpFresh`, `congCase`, `congSletReg` | Value and control congruences. |
| `congInhale`, `congExhale`, `congObserve`, `congNew` | Ghost congruences. |
| `congFork`, `congJoin`, `congDetach`, `congNewlock`, `congAcquire`, `congRelease`, `congDestroy` | Thread congruences can occur even at the inner flag. |

## CLaw

### Inner schemas

All [19 schemas][law] are available at either equation flag. Independence
in a swap means that the later assertion or argument is weakened from
the common context. The body is renamed by `Ren.swap`. Determinacy
and functionality below quantify over **every** environment.

| Constructor | Left to right | Right to left | Conditions and proof handles |
|---|---|---|---|
| `ax` | Family dependent | Family dependent | The family is a parameter. See the separate heap table. |
| `observe` | N | F | Functional family and input entails the lifted witness times top. `CDerOn.observe_beta` uses the entailment. `binder_expansions_fail` includes an instance of this law. |
| `exhaleWeaken` | N | N | Stronger family entails weaker. Forward `CDerOn.exhale_weaken` uses the stronger supplied witness and frame. Reverse `exhale_widen` uses determinacy of the weaker family. |
| `newDiscard` | N | N→D | Unused name. `CDerOn.new_discard`, `new_discard_expand`. |
| `inhaleInhale` | N→D | N→D | Independent. `swap_inhales`, `unswap_inhales` infer the required total availability. |
| `exhaleExhale` | N→D | N→D | Independent, both determinate, `LeEnv`. `exhale_exchange`, `exhale_exchange_back`. |
| `newCommOp` | ? | ? | Independent action argument. Common-body result below. |
| `newCommInhale` | N→D | F | Independent. `delay_new` infers total availability. `new_comm_inhale_back_fails` starts at heap grade `none`, even under N. |
| `newCommExhale` | N→D | ? | Independent and determinate, `LeEnv`. `new_exhale_exchange`. |
| `newCommObserve` | ? | ? | Independent and functional. Common-body result below. |
| `newCommNew` | ? | ? | Two fresh binders. Common-body result below. |
| `inhaleExhale` | N with `LeEnv` | N→D | `Avail` and determinacy of the unit-indexed removal. `CDerOn.inhale_exhale`, `cancellation_expand`. |
| `newInhaleExhale` | N with `LeEnv` | Partial N→D. Total N→D iff the guard below holds. | `AvailNu`, determinate removal. `CDerOn.new_inhale_exhale`, `fresh_cancellation_iff`, `fresh_cell`. |
| `newInhale` | F | D | Surjective `ofName`. `new_inhale_fails` uses a location whose support meets the environment's. `inhale_jump_requires`, `inhale_to_new`. |
| `havocIdem` | N | N→D | `LeEnv`, determinate footprint. `havoc_contract`, `havoc_idem_expand`. |
| `havocAbsorb` | N | F in general. N→D iff the guards below hold. | `LeEnv`, stronger entails weaker, weaker determinate. `havoc_contract`, `havoc_absorb_iff`, `havoc_absorb_fails`. |
| `discard` | ? | D with closure | Unused result of a total read-only region at input `P` and exit grade one. `discard_expand` transports `P` using `roInv`. |
| `duplicate` | ? | F | Given a partial read-only typing at input `P` and exit grade one. `duplicate_expand_fails` uses a constant jump. |
| `commuteRo` | ? | ? | Both regions have such partial read-only typings at the same input. |

Krishnaswami's [MetaLawLeft][left], [MetaLawWeaken][weaken],
[MetaComm][comm] and [MetaCommExhale][exhale] give the indicated
contractions and the first swap typings. The latter prefix the **new**
generators to the previous bound. For example, `new_comm_inhale`
gives `seq inhale (seq new ε)`. The exact-grade proofs then use
inner transfer. [ConcurrentSyntax][syntax] gives `new_new`,
`new_action` and `new_observe` with a **common partial body**
typed under the freshness condition, and an independent witness
and frame for the last two. `swap_fresh` works in either mode
from such a body. These are weaker tests than the two marked columns.

**Name order.** In the closed heap example `apartExit []` requires
two distinct locations. Inhaling a location with footprint emp and
then choosing a fresh one meets this test. In the other order, the
inhale can choose the same location again. The proof shows that
*every* typing of that order must admit a diagonal exit on each live
input, even through framing, existential witnesses and `roInv`.
This is a separate obstruction from replacing `new` by an empty
inhale at an environment that already contains a name.

**Duplication.** Take the read-only region that returns the left
injection in `1 + 1`. Run it once and check the result against
itself with `agree`. This types at `seq observe one` in total
mode. Run it twice and check the two bound variables instead.
The global functionality test now includes environments where
they differ. The proof uses the typing of each direct jump to
show that its continuation has a live input. Even if the program
always returns the same value, the two-binder check fails.

**Availability.** In total mode on live input, a leading fresh inhale
must satisfy ordinary `Avail` (`fresh_inhale_requires`). The schema
for fresh cancellation promises only `AvailNu`, availability beside
states fresh for the new name. The fresh cell in `fresh_cell` meets
that promise. Expanding the total return yields a **partial** typing
at `Fx.one`, but no total typing at any grade. The missing guard for
total expansion is `live → Avail`. For the independent inhale swap
the original total derivation already implies availability of both
families on live input. This argument does not assume every sort
is inhabited.

**Havoc.** Let `Q'` entail `Q`. Reintroducing a leading havoc of
`Q'` before a typed havoc of `Q` requires
`P ⊢ liftA Q' ∗ ⊤`, and, on live total input, `Q'.wk.Avail`
at the unit binder. These conditions are necessary even with D at
any grade (`havoc_requires`). With the stated N source and
`LeEnv` they suffice at the *original* grade. The residual frame
in `havoc_body` accepts every compatible refill, including the
removed resource. Bottom entails emp, yet cannot be removed from
a live empty input. The witness types havoc of emp at `Fx.none`.
Contraction of an arbitrary leading havoc here concerns **typing**.
It gives no equation deleting a state change.

### Outer schemas

All [15 rules][law] require flag `true`. The table concerns the
standard heap. `delay` preserves N in both modes at exactly
`ε` for all seven detach rows. `delay_law` gives the corresponding
schema and `delay_eq` derives the equation from the **left typing
alone**. The proof keeps the handle in the residual frame, including
through disjunction, existential introduction and the child typing
of a fork. No assumption of distinct identifiers is needed for delay.

| Constructor | Left to right | Right to left | Conditions and proof handles |
|---|---|---|---|
| `forkJoin` | Partial source at `none`, no target typing. Total source ? | F | `fork_join_contract_fails` uses the child's obligation token for a lock acquisition. The serial caller has no token. `fork_expansions_fail` starts at `one` without the transfer resource. |
| `forkFork` | ? | ? | Independent second transfer, postcondition and child. The parent swaps the two ID binders. |
| `forkFirst` | ? | F | Local child with the specified total child typing. `return_child` supplies this premise in `fork_expansions_fail`. The serial source has grade `one`. |
| `forkPast` | F | ? | [Fresh-name generation](../ssa-v2/comparisons/fork-past-typing.md) is local and total on emp. The early fork types at `nbOnly`. Delaying it forces a diagonal pair at the exit. |
| `joinJoin` | F | F | `join_join_fails`, by exchanging parameters for reverse. First join returns the second handle. Grade `none`. |
| `detachFork` | N | ? | `Delay.fork` moves the detach into the parent with a weakened argument. |
| `detachJoin` | N | F | `Delay.join`, `detach_join_back_fails` at `none`. |
| `detachDetach` | N | N | `Delay.detach` with the handles interchanged. |
| `detachNewlock` | N | ? | `Delay.newlock` weakens the argument. |
| `detachAcquire` | N | F | `Delay.acquire`, `protected_handle` at `none`. |
| `detachRelease` | N | ? | `Delay.release`. |
| `detachDestroy` | N | F | `Delay.destroy`, `protected_handle` at `nbOnly`. |
| `newlockDestroy` | ? | F in general | `newlock_destroy_fails` at `one`. At input `R.assn ∗ F`, `newlock_destroy_expand` gives both modes in D at `nbOnly.both ε`. |
| `acquireRelease` | F | Total can fail at **all** grades. Exact grade can fail in either mode. | Whole lock and obligation token with frame. See the three cases below. |
| `acquireAcquire` | F | F | `acquire_acquire_fails`, by exchanging parameters for reverse. The first lock protects the second at a lower level. Grade `none`. |

The two-handle and two-lock order examples need an environment
where the respective IDs differ. Only the first handle or lock
is initially present. `join_requires` and `detach_requires`
test initial ownership even through effect transfer. Failure of
unconditional exchange is consistent with [soundness of typed
outer equations][outer], which requires both validities.

Three independent tests apply to whole locks.

1. `acquire_release_contract_fails` uses a live input, grade `none`,
   and an exit with empty domain. The frame and the precise invariant
   both describe the same cell. After acquisition their separating
   conjunction is impossible, so the continuation types by bottom.
   Removing both prefixes exposes an invalid jump. Inhabitation here
   concerns local assertions. No globally compatible pool with that
   protected cell and frame is assumed.
2. `acquire_release_total_fails` starts with a level-zero caller and
   a total return at `one`. The expanded term is partial at `none`
   and fails total typing at every grade. In general
   `acquire_release_expand` works in D at `none` when the lock
   level is absent from the lockset and, for total mode, strictly
   below the caller and every outstanding level. The heap formula
   supplies the no-held condition on release.
3. `round_trip_iff` fixes the empty lockset and caller level ⊤.
   Both modes are possible. The program admits **exactly** those
   grades `ε` with `Fx.none.le ε`. This third case also relates
   S7 to S11 below.

## Std.ax

These are the [12 heap instances][ax] of the inner family. Effect
transfer uses the instance at flag `false`. Initial ownership in
the first two rows means entailment of the lifted specified cell
times top. All continuations may use the threaded syntax.

| Constructor | Left to right | Right to left | Conditions and proof handles |
|---|---|---|---|
| `read` | N | F | Initial ownership. `read_contract`, `read_expansion_fails`. The folded term observes the known value at grade `one.both one`. |
| `writeSame` | N | D | Initial ownership of the same value. `write_same_contract`, `write_same_expand`. |
| `writeWrite` | N→D | N→D | Same address. `write_write_contract`, `write_write_expand`. |
| `allocWrite` | N→D | N→D | `alloc_write_contract`, `alloc_write_expand`. The write targets the fresh address. |
| `allocFree` | N | D | `alloc_free_contract`, `alloc_free_expand`. The returned address is unused after the free. |
| `writeFree` | N→D | N→D | Same address. `write_free_contract`, `write_free_expand`. |
| `commute` | ? | ? | Input entails the lift of the two instantiated, separated specification preconditions times top. Arguments independent, body swapped. |
| `allocNew` | N→D to **partial** at the original effect. Total impossible on live input. | N→D | `alloc_new`, `new_alloc`, `no_total_alloc_new`. The reverse total case has impossible input. |
| `freeExhale` | D and N | D and N | `free_exhale_iff`, `free_exhale_on`. The unit result can occur in the continuation. |
| `readObserve` | D and N | D and N | `read_observe_iff`, `read_observe_on`. The cell contents are bound on both sides. |
| `writeHavoc` | N→D | N→D | `write_havoc_contract`, `write_havoc_expand`. No live total N source in either direction, by contraction and `no_total_cell_havoc`. |
| `havocFree` | N | N→D to partial at the original effect. Total fails on live input. | `havoc_contract` at `Std.eff_leEnv`, `havoc_free_expand`, `no_total_cell_havoc`. |

`write_body` infers a residual frame from arbitrary N typings of
a write with unused unit result. Krishnaswami’s determinate cell
removal identifies that frame after a second access. The existing
`ResourceLaws.cell_room` proof ensures the replacement fits
where the original cell did. A subsequent write, free or reset
tolerates any old contents of the cell. This proves the two
directions independently, with regrading by the respective heap law.

[Public examples][examples] type a real allocation and a free at
`detNb.both one` in total mode. The impossibilities quantify over
D at every grade. In particular `allocFree` can be introduced in
total mode even though going through `allocNew` in that mode fails.
The [local agreement proofs][ax] and [pool results][outer] address
semantic validity. They do not decide the general one-sided commute test.

## S11 and T4

S11 in the threaded numbering asks about **effect transfer**.
For a derivable inner equation the pinned `eqEffectReg` or
`eqEffectLab` transfers the promises of a partial typing to an
*already typed* term, keeping its own mode. Labels must agree
after erasing effects. The semantic question T4 asks whether the
equality relation preserves the effect predicates.

[Krishnaswami’s `Std.keepsEff_teqEq`][teq] proves T4 for typed
tree equality on the standard heap. [OuterSoundness][outer] uses
this relation for the inner flag and proves standard soundness
for both flags.
For semantic pool equality, `region_effects` and `label_effects`
give transfer in both directions for sequential denotations with
`AdmitsEmptyTokens` at every relevant input. `effect_region` and
`effect_label` use this criterion with the two typings and either
derivable equation flag. In general `roundTrip_eq` derives the outer
whole-lock equation at the permissive unit exit. `not_keepsEffAt`
refutes semantic transfer for each predicate separately.
`roundTrip_not_inner` excludes an inner derivation on an inhabited
context. The new `round_trip_iff` gives the corresponding **syntactic**
grade obstruction in both modes. Safety, totality, equation derivability
and grade preservation are four separate questions.

## Reproduce the audit

The [client][examples] uses only public imports. Run in the repository
with the locked dependencies.

```sh
m=Silmaril.SSA.ThreadS7.Examples
lake --wfail build +$m
lake env lean -DwarningAsError=true -DautoImplicit=false Silmaril/SSA/ThreadS7/Examples.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
d=$(mktemp -d)
{
  echo 'import Silmaril.SSA.ThreadS7.Thms'
  sed -nE 's/^theorem ([^ ]+).*/#print axioms SSA.ThreadS7.\1/p' Silmaril/SSA/ThreadS7/Thms.lean
} > "$d/Audit.lean"
lake env lean --root="$d" -DwarningAsError=true "$d/Audit.lean"
```

The following check requires every pinned constructor name **exactly
once** in the appropriate table. It checks coverage of the index.
Question marks, source restrictions and common-body premises remain
material limits on the mathematical results.

```python
from collections import Counter
from pathlib import Path
import re

text = Path("docs/ssa/guides/ssa-thread-s7.md").read_text()
root = Path("Silmaril/SSA/Krishnaswami")
for title, path, n in [
    ("CDer", "Conc/Rules/Thms.lean", 116),
    ("CLaw", "Conc/EqLaw/Thms.lean", 34),
    ("Std.ax", "Std/AxAgree/Defs.lean", 12),
]:
    name = title.split(".")[-1]
    source = (root / path).read_text().split(f"\ninductive {name} ", 1)[1]
    source = re.split(r"\n(?=\S)", source, maxsplit=1)[0]
    names = Counter(re.findall(r"^  \| (\w+)", source, re.M))
    rows = text.split(f"\n## {title}\n", 1)[1].split("\n## ", 1)[0]
    keys = Counter(k for row in rows.splitlines() if row.startswith("| `")
                   for k in re.findall(r"`(\w+)`", row.split("|")[1]))
    assert len(names) == n and set(names.values()) == {1}
    assert keys == names, (title, names - keys, keys - names)
    print(title, n)
```

[api]: ../../../Silmaril/SSA/ThreadS7/Thms.lean
[checklist]: ../ssa-v2/release.md#s7-and-eliminating-a-typing-premise
[examples]: ../../../Silmaril/SSA/ThreadS7/Examples.lean
[der]: ../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[law]: ../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean
[ax]: ../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[effect]: ../../../Silmaril/SSA/Krishnaswami/Std/Eff/Thms.lean
[teq]: ../../../Silmaril/SSA/Krishnaswami/Std/EqTEqEff/Thms.lean
[stdbeta]: ../../../Silmaril/SSA/Krishnaswami/Std/MetaBeta/Thms.lean
[stdrewrite]: ../../../Silmaril/SSA/Krishnaswami/Std/MetaRewrite/Thms.lean
[alloc]: ../../../Silmaril/SSA/RestrictiveExits/Allocating.lean
[total]: ../../../Silmaril/SSA/RestrictiveExits/Terminating/Thms.lean
[rules]: ../ssa-v2/comparisons/rules.md#threaded-judgements
[beta]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaBeta/Thms.lean
[betalab]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaBetaLab/Thms.lean
[inv]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaInv/Thms.lean
[weaken]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaLawWeaken/Thms.lean
[eta]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaEta/Thms.lean
[etaval]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaEtaVal/Thms.lean
[rewrite]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaRewrite/Thms.lean
[stoup]: ../../../Silmaril/SSA/StoupRead/Standard/Thms.lean
[syntax]: ssa-concurrent-syntax.md
[left]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaLawLeft/Thms.lean
[comm]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaComm/Thms.lean
[exhale]: ../../../Silmaril/SSA/Krishnaswami/Conc/MetaCommExhale/Thms.lean
[outer]: ssa-outer-soundness.md
