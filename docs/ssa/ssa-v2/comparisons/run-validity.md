# Partial triples on SC pool runs

[**Neel Krishnaswami**][credit], *ssa-v2*, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`, decision 67 in
`notes/lab-assertions-fork.md` and `notes/concurrent/invariant-safety.md`
§§1.1, 3.2–3.5, 4. **An annotated proof of a partial typing gives a
run triple with the same assertions and effects. The converse fails
for fixed fork annotations.**

These are independent Silmaril proofs. At this revision
`lean/SSA/SC/Conc/Valid.lean` still interprets partial typings through
thread safety. The extension uses the released indexed calculus
(`CTm9BA`, `scPart`, `SafeDRev`) and the original separation
institution. The [layer guide](../krishnaswami-message.md) explains
the source names. Import `Silmaril.SSA.Refinement.RunValidity.Thms`.
Names below are in `SSA.Refinement.RunValidity`.

The [bridge to Krishnaswami’s subsequent live stop criterion](run-validity-bridge.md)
proves agreement for all calculus triples and, under W1, arbitrary indexed posts.
[Sequencing with live children](run-bind.md) supplies the calculus law
`SafeRel.Seq` from run premises and explains which fresh names the
continuation must cover.

## What a triple guarantees

[ValidRuns][defs] requires the initial names to support the tree.
Choose **any** named environment, larger initial knowledge, table, id
and optional token satisfying `Start`, `StopOk` and `Fits`.
At every finite prefix of `Pool.sys`, including the empty prefix, three tests apply.

| Clause | Lean projection | Guarantee |
|---|---|---|
| R-f | `prefixes`, first conjunct | No live thread has a [local fault](localoutcomes.md). At a base action every compatible frame is checked for faults and every outcome fresh for the known names must preserve that frame. |
| R-r | `returns` | Every outbox entry belongs to the principal and satisfies the return post at the current knowledge. Collection later cannot undo this test. |
| R-s | `prefixes`, second conjunct | If the principal takes a `StopStep`, its deposited part satisfies the stop post immediately afterwards and after every finite suffix. |

A token requires the stop post to imply its formula at every knowledge
set. Without a token the stop post must be empty. The event retains
the selected thread id. [`StopStep.step` and `StopStep.deposit`][runs]
show that it is a scheduler step and consumes the token, leaving the
part in the thread table or joining it to the rest. The history test
survives removal of a table entry by a later join.

## Comparison with the outbox proof

The [earlier development](outbox.md) at `a2ebf544` checks a live stop
node at *every* larger knowledge set. The event test checks actual
suffixes. [`of_outbox`][runs] always converts the former into the latter.
For **fixed stop posts** `fixed_stop_iff` proves equivalence, even if
the return post uses names. `noFault_iff` identifies the two fault
checks on fitting pools. By `can_stop` a fault-free live stop has a
legal step, so testing even its empty suffix suffices for the converse.

| [Run API][runs] | Premises and scope |
|---|---|
| `of_safe`, `of_fixed` | Revised safety implies validity when both posts grow with knowledge. Fixed posts need no further hypotheses. |
| `of_original` | Original safety with a fixed exit and empty stop post. The original principal stays safe for no stop while live. No conversion of release clauses or blanket precision premise is needed. |
| `ValidRuns.refine_exit` | Finite coverage carries a fixed exit down. A lower run triple with any exit supplies support, fault exclusion and stop history. |
| `ValidRuns.down` | The released `LeSRev` supplies lower safety for any return. Requires a fixed return post and monotone stop post. |
| [`read_only`, `ValidRuns.ro_inv`][ro] | For `RoU` and a monotone stop post, every returned part equals the entry part. Intersect this fact with any existing run post. Bottom need never return. |

[Private-name counterexamples](refinement-a2ebf544.md) apply directly.
`IndexedPosts.fixed_count` refutes unrestricted indexed H2 through
`returns`. `hidden_count` refutes indexed H3 even for a monotone
return post, by `of_outbox` and `returns`. The calculus projects its
exit predicate independently of the final known-name set.

## From a derivation to a client

* [`runPart`][direct] uses Krishnaswami's `SafeRel.ValidReg` and
  `ValidLab` for `Region` and `Label`. Entry knowledge covers the
  valuation, the owned part and, for labels, the input exit. At return
  `postP` asks for a final lockset with which the part satisfies the
  exit assertion. The principal stop post is empty. `ret`, `cons`
  and `knMono` work on the relation itself.
* [`Institution.region_iff` and `Institution.label_iff`][inst] identify
  direct triples with validity of native contract sentences. For the
  original syntax, `Original.region` and `Original.label` carry
  existing institutional proofs to the new reading of the same sentences.
* [`of_annotated`][api] converts `CJudg9BA.Valid`, preserving effects
  and total judgments. `sound_std` starts at `CDerOn9BA` with
  equivariance, no invention, W1, local actions, valid primitive specs
  and both inner effect-transfer rules disabled. With other rule sets,
  first discharge the premises of the applicable annotated soundness
  theorem. `region_of_total` and `label_of_total` give partial
  consequences of total proofs.
* `Region.down` and `Label.down` transfer the triple under pointwise
  released refinement without a lower typing. Their `refine_exit`
  variants change the exit assertion using a lower triple and pointwise
  `ShowsLe`. Neither operation proves a new effect judgment.

[Examples.program][examples] discharges the derivation premises for
Krishnaswami's allocation, child write, join, read and free program.
The [client][client] instantiates a fitting start and extracts the value
1 and fault exclusion. [A second client][stop] takes an actual detached
stop. `Examples.n5` uses the standard fork–join example with a known
zero cell and wide transfer annotations. The exact exit is valid on
runs although the annotated join must also accept value 1.
`Outbox.N5.starts` and `ends` witness a completed run.

## Boundaries and reproduction

This proves the method sound without assuming the O4 rule package.
It does not construct `Safety.Moded` for run premises alone
(including sequencing, framing, name forgetting, loops and fork),
transport arbitrary stop histories across a no-fault-only order,
or change syntactic effect rules. The intersection theorem concerns
observed parts. It does not identify two existential lockset witnesses.
Equation validity retains its original two safety checks. Equality,
progress, fairness, and adequacy of run-only premises for the erased
scheduler or release/acquire memory are separate obligations.

```sh
root=Silmaril.SSA.Refinement.RunValidity.Examples
lake build --wfail "+$root"
for test in Client Stop Audit; do
  lake env lean -DwarningAsError=true "tests/ssa/run-validity/$test.lean" || exit 1
done
lake env leanchecker --fresh "$root"
make check CHECK_TARGETS="+$root"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/Refinement/RunValidity/Defs.lean
[runs]: ../../../../Silmaril/SSA/Refinement/RunValidity/Runs.lean
[ro]: ../../../../Silmaril/SSA/Refinement/RunValidity/ReadOnly.lean
[direct]: ../../../../Silmaril/SSA/Refinement/RunValidity/Direct.lean
[inst]: ../../../../Silmaril/SSA/Refinement/RunValidity/Institution.lean
[api]: ../../../../Silmaril/SSA/Refinement/RunValidity/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/RunValidity/Examples.lean
[client]: ../../../../tests/ssa/run-validity/Client.lean
[stop]: ../../../../tests/ssa/run-validity/Stop.lean
