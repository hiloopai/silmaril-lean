# Which SC assertions admit a fitting start?

**[Neel Krishnaswami][notice]** introduced the SC run predicates, the
return theorem and the first sequencing rules in *ssa-v2* at
`9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. He asks in
`notes/concurrent/invariant-safety.md` §7.10 (L1) whether membership
in an assertion ensures a fitting start. **It does not**, even on the
standard heap with a precise, inhabited invariant.

## A whole unheld lock

[Silmaril's example][defs] owns a cell at address `a` and the whole
unheld lock `ℓ`. The lock protects a cell at `b`. Both cells may hold
any value.

| Addresses | Assertion and invariant | Fitting start |
| --- | --- | --- |
| `a ≠ b` | Both inhabited | Every member fits. Store a separate cell at `b` in the free table entry. |
| `a = b` | Both inhabited | No member fits. The table would have to own the same heap address as the thread. |

The assertion is a separating conjunction of the thread's cell and
a **lock token**. The cell stored in the lock table is checked when the
pool fits. This explains how the assertion can have members even when
none can occur in a starting pool.
The [local totality example](fitting-local-total.md) uses this distinction
to test the unrestricted fork premise in P6.

```lean
module
import Silmaril.SSA.RunEffectStarts.Thms

open SSA SSA.Designated.SC.Std SSA.RunEffects.Starts
open scoped ProdAlg

example (D : Finset ℕ) :
    ∃ q ∈ (ownsWithLock (A := ℕ)).assn.sat (((PUnit.unit, 1), 1), 0),
      ¬ SSA.SC.Pool.HasStart (model ℕ).sig PUnit (thr ℕ).sem D q.1 :=
  aliased_no_start 0 1 D
```

- [`SSA.Pool.HasStart.free_compatible`][pool] extracts a precise
  invariant and a witness compatible with the **whole** owned part
  from two separate slots of the fitting pool.
- [`SSA.RunEffects.Starts.hasStart_withLock_iff`][lock] proves the
  converse for one free lock, no other owned tokens and an invariant
  containing only token-free states. Precision and a compatible state
  suffice. The proof builds a good table and uses an empty observer.
- [`heap_start_iff`][api] reduces the test to `b ∉ h.dom`.
  `ownsWithLock_nonempty` and `assertion_start_iff` prove both rows
  above, for every reservation and nominal result type. These are
  claims about assertion members. They imply no failure of a run
  that started from a fitting pool.

## The three original modules

Import [`Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms`][seq]
for all three. The first three entries in the [source manifest][manifest]
give exact SHA-256 hashes and individual imports. This pin has the
same Lean tree as `4b7f6b50`, and the three files are unchanged in
the [nine-module release](../krishnaswami-run-effects.md). The existing
[public names][names] refer to the same kernel constants. The
[bridge][compat] identifies each pool predicate with its
`SSA.RunEffects.Reserved` counterpart. Neither the source port nor the
[earlier meanings](../reserved-effects.md) require replacement.

The following compares §7.10 with the actual statements.
Unqualified author names are in `SSA.SC.Pool`.

| Finding | Checked statement and limits |
| --- | --- |
| L1 | [`HasStart`][start] asks for some named observer, table, thread ID and token at a reservation containing `D`. The pool must fit. [`Reserved.Admits.iff_hasStart`][compat] gives an equivalent stationary-frame test, independent of the tree and reservation. [`LeRet.ret_unique`, `not_bot`, `mem_post`][end] require a start. Without one, `LeR.of_not_hasStart` compares any two supported trees. |
| L2 | `LeRet.exists_end` works beside **any** observer with no moves, given a particular start and fit. `Env.quiet` stores the frame in its state, so permutations can move the frame. `HasStart.quiet` supplies such an observer. |
| L3 | `LeRet.supp_ret` gets support directly from the return bound. `supp_ret_of_forget` shrinks an enlarged reservation using a fitting run, W1, machine and formula equivariance and original support of the tree and part. `RoR.forget` also handles parts without a start. |
| L4 | [`RoR.bind`][seq] asks for a supported continuation at a witnessed return bound, and validity of the composite. Silmaril's [`SSA.Pool.RoR.bind_of_post`][pool] tests only post-admitted values at the unchanged part. The continuation's bound may reserve extra names. The post can vary with the reservation without monotonicity. |
| L5 | `NbR.fork` checks validity of the node, and validity **and** nonblocking of child and parent at each fresh ID and legal split. The parent receives the handle. The child's stop post uses the handle's formula. |
| L6 | [`NbR.ret`][eff] compares only joint deadlock with bottom. Silmaril's [`SSA.Pool.hasStart_iff_ret_not_le_bot`][pool] shows that the full comparison of a supported return with bottom fails exactly when a start fits. Full continuation refinement would be too strong a premise for nonblocking sequencing. |

In L3, `RoR.forget` keeps the tree and owned part fixed while shrinking
the set of known names. To rename all three together, use Krishnaswami's
later [`RoR.smul`](krishnaswami-perm-runs.md#apply-the-rule). It requires
machine and formula equivariance and works without W1 or a fitting start.

L4 and L5 use W1 (support of joins), persistent actions, machine and
formula equivariance and no invention. The indexed-post rule also
requires `D` to cover the part and prefix validity for that post.
[The client][client] uses this rule with `Reserved.RoR`, exhibits two
distinct return bounds in the aliased case and separates nonblocking
from full refinement in the other case.

## Rules added later

All four rules left open at the end of this version of §7.10 now
have Krishnaswami proofs. His [`94785256` release][later] supplies
`NbR.bind` and `NbR.node` with a nonblocking prefix. It proves
`DetR.nbR` with I0, excluding steps with an empty outcome set.
The [blocked-branch example](../krishnaswami-run-effects.md#why-i0-matters)
shows why I0 matters. [`NbR.dagger`](krishnaswami-effect-gen.md)
at `d3fc7e26` uses valid, nonblocking rounds and an invariant preserved
on feedback. [Silmaril's deterministic sequencing theorem](../deterministic-sequencing.md)
addresses a separate premise of the later typing rules.

## Check the import and proofs

The source comparison covers 59 public types, including 52 theorem
statements, and seven definition values. Five types and one value
needed kernel checks for definitional equality after name translation.
Generated matchers and internal proof terms can differ.

```sh
m=Silmaril.SSA.RunEffectStarts.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
awk -F '\t' 'BEGIN { print "module\nimport Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms" }
  $3 ~ /^SSA[.]SC[.]Thread[.]EffR(End|Seq)?$/ { print "#guard ``" $1 " == `" $2; n++ }
  END { if (n != 59) print "#guard false" }' docs/ssa/ssa-v2/run-effects-names.tsv |
  lake env lean -DwarningAsError=true --stdin
lake env lean -DwarningAsError=true tests/ssa/run-effects/FittingStarts.lean
lake env leanchecker --fresh "$m"
audit=$(mktemp -d)
sed 's/Name.mkSimple/String.toName/g' tests/ssa/krishnaswami/ClosureAudit.lean > "$audit/Audit.lean"
lake env lean --run "$audit/Audit.lean" 0 RunEffectStarts \
  KrishnaswamiRunEffects.Thread.EffR KrishnaswamiRunEffects.Thread.EffREnd KrishnaswamiRunEffects.Thread.EffRSeq
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
[manifest]: ../delta-run-effects.tsv
[names]: ../run-effects-names.tsv
[api]: ../../../../Silmaril/SSA/RunEffectStarts/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunEffectStarts/Defs.lean
[lock]: ../../../../Silmaril/SSA/RunEffectStarts/Lock/Thms.lean
[pool]: ../../../../Silmaril/SSA/RunEffectStarts/Pool/Thms.lean
[eff]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffR/Thms.lean
[start]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Defs.lean
[end]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Thms.lean
[seq]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRSeq/Thms.lean
[later]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRBind/Thms.lean
[compat]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Compatibility/Thms.lean
[client]: ../../../../tests/ssa/run-effects/FittingStarts.lean
