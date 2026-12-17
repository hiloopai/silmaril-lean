# Base S2 · Which parts of a ghost witness does the producer use?

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10–11 and 6.1,
`notes/lab-assertions-theory.md` §§1.3 and 1.9, and
`lean/SSA/Ref/{RulesTotal,Sound}.lean`.
The tests and proofs below are independent extensions to the base
calculus. They use the five standard heap contracts, standard
effects, no region axioms and infinite decidable names.

**An inhale can offer a pair of addresses, one known and one
arbitrary. The producer can return the known component even when the
other equals the newly added address.** For [visible exits][cell]
the [code test][defs] below proves the original single-address equation
in such cases. The producer, its caller and alternate implementations
can have proofs using all 123 rules.

## Read the test

The protected set contains the names visible in the caller but absent
from the producer parameters. Track the return value and *incoming
pointers* to this set. The heap can own protected keys, including
cycles inside the set.

| Command | What `SSA.BasePreservation.PointerFlow.Checked` requires |
| --- | --- |
| Pure commands, all five actions, generation, exhale, stoup binding and recursion | Check subterms. An action may use the fresh reply rule. Both partial fix and total fix with a variant are allowed. Parallel is excluded from checked code. |
| Observation | Jump directly, or prove `Agrees` for the assertion. At a fixed environment **including the witness**, take any set disjoint from its names. If one offered heap has no pointer entering the set, every alternative must preserve this. Exactness per witness suffices. Alternatively, keys may vary if each stored pointer targets its own key or a name in scope. |
| Inhale with body `r.subst σ` | Check `r`. For every offer, `Acquires` requires the projected parameters of `r` to use only pre-inhale names. Every acquired pointer must target its own key or a pre-inhale name. No bound on keys or discarded witness components. Use `Checked.inhale` for the identity projection. |

## Use the proofs

| [Public API][api] | Result |
| --- | --- |
| `output`, `typed` | For any substitution, require `NoChoice`, no isolated output on enabled inputs and no incoming pointers on admitted input heaps. `typed` retypes the substituted checked program at the stronger exit, keeping **either mode and every grade**. |
| `fresh`, `compare`, `equation` | Use just the trial for checked code. Alternatively, give an equation at the ordinary exit to checked code on the fresh inputs or at a substitution. Its partial typing follows from the equation. [Promotion][promotion] supplies a total representative. |
| `staged` | Apply an earlier typed edit and [relay observations][relay] before allocation. Only the resulting program needs to pass. Keep the original equation. |
| `WithSites.substitute`, `WithSites.weaken`, `meet`, `ex` | Check the visible producer at each replacement, optionally after editing and staging. Reuse earlier `ProtectedNames.Supported` subproofs. This covers all four judgments and both record equations, with no disjointness or witness-sort condition. |

The [typing induction][replay] reuses the earlier [protected-name
proof][old]. At a read, a safe key cannot store a protected address.
For observations and exhales, [functionality][promotion] bounds the
witness on the actual footprint. The [frame][ghosts] remembers that
one such footprint exists. Agreement then protects every alternative.
At an inhale the proof records that the witness was admissible and
[checks the projected environment][check]. Hidden variants and
existential parameters need no freshness condition. At return an
escaping visible name occurs in the reply or as a pointer at an old
key. [Both routes][transport] exclude a collision.

## Live test and boundary

[The example][example] generates an address and passes it to a label.
The label inhales an empty footprint with the pair described above,
exhales the footprint and returns the first coordinate. A value
rewrite and cancellation justify the nonblocking trial.
`Example.remaining` puts the producer in the visible branch of the
earlier residual test. `outside_relay` excludes **both** observation
passes after **every** disjoint edit. `comparison` proves the equation.

The check can still fail when an acquired address is used without
the projection bound or when an observation changes which pointers
enter the protected set. Partial promotion may help if there is
another implementation. The general visible case and both [record equations][records]
are separate from the [isolated counterexample](inline-independence.md).

Run the [public clients][client] from the repository root.

```sh
m=Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/PointerFlow.lean
lake env leanchecker --fresh $m
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/PointerFlow/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/PointerFlow/Thms.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/PointerFlow/Example/Thms.lean
[replay]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Replay.lean
[ghosts]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Ghosts.lean
[check]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/PointerFlow/Check.lean
[transport]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/PointerFlow/Transport.lean
[client]: ../../../../tests/ssa/PointerFlow.lean
[old]: base-protected-names.md
[cell]: base-isolated-cell.md
[promotion]: base-visible-addresses.md
[relay]: base-observation-relays.md
[records]: ../release.md#from-weakening-to-record-equations
