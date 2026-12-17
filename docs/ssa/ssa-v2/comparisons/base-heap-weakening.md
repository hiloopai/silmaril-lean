# Base S2 · Weakening through recursive heap producers

**Choice, feedback and fresh-only observations do not suffice for a
counterexample.** In the full five-action heap table, weakening holds
if every replacement producer is free of inhales. Some producers with
inhales are also covered. [`failure`][api] proves a necessary condition
for any counterexample to unrestricted weakening, even at a typing
judgment. That general question remains open.

**[Neel Krishnaswami][notice]** wrote *ssa-v2*, the base rules, heap
schemas and semantic soundness proofs. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.7–4.11, 6.1 (S2),
`notes/lab-assertions-theory.md` §§1.3, 1.9 and
`lean/SSA/{Ref/{Replace,Sound},Std/{Specs,AxAgree}}.lean`.
The results and example here are independent Silmaril work.

For arbitrary pointer refills before a free or overwrite, expanded
allocations and comparisons on nonexact inputs, see
[eliminating ghost acquisitions](base-heap-ghost-lowering.md).

## The judgment and its premises

Use [`WithHeap`](allocation-congruence.md#which-equations-are-available).
It has all 123 base rules, the five contracts (allocate, read, write,
free, choose), standard effects and the [heap schemas][table] at
semantically valid endpoints. Names are infinite with decidable equality.
The [empty-table refutation](inline-independence.md) and the
[extra-allocator refutation](signature-weakening.md) use different signatures.

The [replacement rule][rules] requires an exact input (at most one
owned heap per parameter tuple), and a unique heap and functional answer
**at each fixed tuple and private witness**. It also requires a total
nonblocking producer typing and two partial caller typings. After a
substitution, the old exit only checks freshness for the formal parameters.
Replacement now checks it against the **whole caller environment**.

| [API in `SSA.HeapWeakening`][api] | What suffices |
| --- | --- |
| `region`, `label` | Any typing. Pass observations to labels even inside recursive blocks and after fresh allocations. Derive equality and preserve mode, grades and assertions. Leave parallel nodes intact. |
| `strong`, `compare_noInhale` | Give a **total** typing at the substituted old exit on any subdomain of the substituted precondition. Without inhales, its grade is arbitrary. Derive nonblocking at the stronger exit for the relayed implementation and the specification equation for the **original** program. No output visibility or bound on recursion is required. |
| `compare_visible` | Alternatively, allow inhales whose answers and offered heaps use only names already in scope. Require the old nonblocking grade and exclude [isolated outputs](base-isolated-cell.md) on enabled parameters. |
| `fresh`, `fresh_of_noInhale`, `equation` | Solve the one-address trial directly on fresh inputs, or use the ordinary transported typing at a given substitution. No premise about executions at aliases in the trial. |
| `site`, `Checked.substitute`, `Checked.weaken` | At recursive replacements, check the producer syntax and transport **all three** premises. If the private name cannot escape, skip the syntax check. [`Checked`][defs] also admits the [finite test](base-observation-congruence.md), which allows any proof of the original producer typing. Other rules are unrestricted. All four judgments retain their original modes and grades. |
| `meet`, `ex` | Supply [`Entry`][defs] for each premise, including checked partial typings on both sides. Derive both typings and the label equation on the union of entry domains or after hiding a witness. Intermediate terms may depend on the witness. |

## Why the original terms compare

1. [Lift the fresh tail equation][relay] by expanding both allocations
   as generation followed by acquisition. [Structural label
   congruences](base-observation-relays.md) survive meet, witness hiding
   and the loop variant. No general record equation is used.
2. [Protect the extra names][tighten] in the relayed typing. A functional
   observation followed by a direct jump can preserve the *actual* heap
   by read-only invariance. Exhale consumes a determinate part. At the
   root, exchange the output witness for one avoiding the caller's names.
   With confined inhales, [recover the grade](base-exit-guard.md) by
   distinguishing the stronger exit on enabled inputs.
3. For a [bare comparison][producer], replace on the restricted
   domain and weaken the specification's exhale. At a [caller][relay],
   transform both typed sides, including the same continuation under the
   ghost binders. Reapply replacement and compose the two equations.
   The [substitution proof][contexts] eliminates every auxiliary schema.

## What would a counterexample need?

For any derivable judgment whose weakening fails, `failure` gives a
replacement with all three premises derivable at **every** substitution.
Its equation is derivable originally and fails at some pure substitution.
The old exit admits a name visible only in the larger context. This
collision concerns the assertion, and can include unreachable outcomes.

The producer fails [`Ready`][ready] after relaying through allocation.
It must have an inhale outside parallel nodes. Either an inhale offers
names beyond its local parameters, or some enabled parameters admit an
isolated output cell. These are necessary conditions. No failure for such
producers or unrestricted proof of the two record equations follows.

## Try a recursive choice

[`Example.code`][defs] allocates in the first of two blocks. An observation
rejects an alias with the old address but need not identify the offered
cell's key with the reply. The scheduler chooses direct return or feedback
to the second block. [`typing`][typing] uses a decreasing two-element
variant. The result is unit and the only private name is an isolated key.

[`no_raw`][boundary] excludes **any** equation for the guard on the
ordinary allocation post, even reflexivity. `stopped` excludes the pass
that stops at allocation and `not_path` excludes the finite grammar.
Yet `comparison` holds at every substitution. The [public client][client]
also checks the necessary inhale condition and both entry corollaries.

```sh
m=Silmaril.SSA.HeapWeakening.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/HeapWeakening.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 HeapWeakening
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[table]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[api]: ../../../../Silmaril/SSA/HeapWeakening/Thms.lean
[defs]: ../../../../Silmaril/SSA/HeapWeakening/Defs.lean
[relay]: ../../../../Silmaril/Proofs/SSA/HeapWeakening/Relay.lean
[tighten]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Thms.lean
[producer]: ../../../../Silmaril/Proofs/SSA/HeapWeakening/Producer.lean
[contexts]: ../../../../Silmaril/Proofs/SSA/HeapWeakening/Contexts.lean
[ready]: ../../../../Silmaril/SSA/BasePreservation/ObservationRelay/Defs.lean
[typing]: ../../../../Silmaril/Proofs/SSA/HeapWeakening/Example/Typing.lean
[boundary]: ../../../../Silmaril/Proofs/SSA/HeapWeakening/Example/Boundary.lean
[client]: ../../../../tests/ssa/HeapWeakening.lean
