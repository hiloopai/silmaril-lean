# Base S2 · Binding a witness used by the implementation

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.8, 4.10–11 and 6.1,
`notes/lab-assertions-theory.md` §§1.3 and 1.9, and
`lean/SSA/Ref/{Sound,Replace}.lean`.
The construction and proofs here are independent. They allow all 123
base rules with the five standard heap contracts, standard effects,
infinite decidable names and no region axioms.

**Protect the caller's address. The reply may reveal an auxiliary
address used to prove the comparison.** For a [uniformly visible
producer][visible], one can find a partial implementation *in a larger
context*. The theorem builds an equivalent total program in the
caller's context, with the original grade.

## Apply the comparison

Use [`SSA.BasePreservation.WitnessPrograms.fresh`][api]. Write
`R` for the exact input of the [single-address trial][cell] and
`K` for the stronger exit, requiring freshness for the old parameters
and the added address. Supply the trial and exclude isolated outputs
on enabled inputs. Introduce a logical witness of any sort.

| What to prove in addition | What may depend on the witness |
| --- | --- |
| `R.Entails H.ex` | The input predicate `H`. No fixed witness, pure selector or support bound. |
| Partial typing of the alternate region at `K.wk` on `H` | The entire program and proof. Use **any** grade. Construct `K` before adding the witness. |
| Compare the original region, weakened under the witness, to the alternate on `H` | The comparison exit and all cuts. No weakened trial proof is required. |

The conclusion is `Proven (ProducerTest.fresh p)` for the original
producer and specification. Use `equation` for a simultaneous substitution
and then [`ProducerTest.call`][call] for any typed caller and compatible
frame. `promote` preserves totality and grade even without exactness or
nonblocking, provided one witness per enabled environment works for
every input heap there.

For [finite heap blocks with observations](base-observed-heaps.md),
a backward safety check supplies both the comparison and a total
implementation, even when every trial proof needs fresh allocation.

## How the witness disappears

The [program][defs] inhales the empty footprint with **any** witness
satisfying that uniform input condition, exhales the empty footprint
and runs the alternate with the witness still in scope. Exactness
makes the ordinary existential entailment sufficient. The empty
footprint fits beside every frame. Off the input domain all witnesses
are offered. If the input is nowhere inhabited, use the bottom rule.

The [binding proof][bind] works at arbitrary stoups. `typed` preserves
the mode, `congruence` compares two such programs and `close` cancels
the two ghost steps on the witness-independent side. The endpoint
typing for cancellation comes from the given equation and the **region**
existential rule. Only weakening by unit is used in this construction.
[Promotion][producer] then restores the grade and compares the producer
with its specification.

## An alias that typing must consider

In the [example][example], the caller names `x`. Choose any `b ≠ x`.
No equivariant function of `x` can make this choice. The original
program inhales a location `y` and returns it. The alternate observes
`b` when `y = x`, and `y` otherwise.

- `no_direct` excludes every typing of the original at the stronger exit.
- `restricted` types the alternate there. `forced` and `no_full` show
  that **every** typing on an inhabited domain must allow the reply
  `b`. The [inhale test][probe] can supply `x` to the continuation.
  This imposes a syntactic obligation even if a fresh representative
  of a run avoids the alias.
- `equivalent` uses explicit generation and the observation law.
  `comparison` binds the alternate's witness. The example also admits
  a direct proof by [changing the original inhale to generation][generation].

The construction still needs a comparison and a partially typed
implementation in the witness context. The trial alone has not
supplied them in general. The visible case and both [record equations][records]
are separate from the [isolated counterexample](inline-independence.md).

Run the [public clients][client] from the project root.

```sh
m=Silmaril.SSA.BasePreservation.WitnessPrograms.Example.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/WitnessPrograms.lean
lake env leanchecker --fresh $m
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/WitnessPrograms/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/WitnessPrograms/Defs.lean
[bind]: ../../../../Silmaril/Proofs/SSA/BasePreservation/WitnessPrograms/Bind.lean
[producer]: ../../../../Silmaril/Proofs/SSA/BasePreservation/WitnessPrograms/Producer.lean
[probe]: ../../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/WitnessPrograms/Example/Thms.lean
[call]: ../../../../Silmaril/SSA/BasePreservation/ProducerTest/Thms.lean
[client]: ../../../../tests/ssa/WitnessPrograms.lean
[visible]: base-visible-addresses.md
[cell]: base-isolated-cell.md
[generation]: base-inhale-new.md
[records]: ../release.md#from-weakening-to-record-equations
