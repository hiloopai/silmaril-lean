# M9 in the fixed standard heap

**Neel Krishnaswami** wrote *ssa-v2*, including the label calculus and
its soundness proof. See the [notice][notice] for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The obstruction below is
new. It concerns base §§4.1, 4.6, 4.9 and theory/proofs §5.5.

**[Defined fix-ignores is underivable in general under the five standard
contracts](standard-reset-loop.md).** That proof uses repeated marks on
a divergent execution. This page explains the limits of two earlier methods.
Deterministic removal
can require an underivable equation. Conversely, an observer can disprove
that equation and still accept *every* instance of fix-ignores with a
derivable premise.

## The local equation

Use `SSA.StandardReset`. The [definitions][defs] fix `Std.model ℕ`,
`Std.specs ℕ` and `HeapTypicality.effects ℕ`. The region-equation table is
empty. In particular, neither the [extra round equation][token] nor the
[heap equations for a mutable cell][cell] are hypotheses.

Let `M = inv P Q` and `H = entry Q`. The [removal derivation][endpoints]
uses the equation “reset then remove = remove” at input `M`. The following
results concern derivability in **all** of `Ref.Der`.

| Claim | Evidence in the [public header][api] |
| --- | --- |
| A precise, inhabited counterexample to local removal, with both partial typings and nominal equality | `precise`, `spread`, `inhabited`, `defined`, `separation` |
| Failure for any precise Q with a spread fiber at one inhabited input | `not_removal` |
| Replacing removal by a total deterministic map into any other label type cannot work **if the proof requires that map to absorb H** | `no_total_absorption` |
| With a derivable ro, det or nb annotation, a partial label provably absorbing H must admit divergence and have no finite exit there, on every frame | `absorption_forces_divergence` |

A spread fiber has at least two heaps. For each name some nonempty member
avoids it, including in stored values. In the [example][triangle], take
three distinct addresses from the environment. Each directed edge of
the triangle owns 0 at its source and 1 at its destination. Two different
edges disagree on their shared cell, so both cannot occur in one whole
heap. Each vertex is absent from the opposite edge. The assertion is
equivariant and the loop argument is unit. A family owning a fixed
address does not satisfy this spread hypothesis.

## Why this does not refute the loop equation

The [induction][induction] interprets the same trees with a bit set by
unit inhales of spread families. Its preconditions include all visible
heap frames. Faulting steps block in the test. The test is an invariant
of derivations, with no claim that it implements the nominal ghost laws.
In particular, [availability and precision][ghost] prevent a cancellable
inhale from setting the bit, even under a fresh binder. [Effect
predicates][predicates] force progress and preservation of the bit on
finite exits. An absorbing label must instead set it on every finite
exit from false (`must_mark`).

Write `c = t`, `d = onBack Q t`, and use † for iteration before the
exit handler. The premise compares `d` with `H;d`. It supplies the
simulation square because `d` runs `c` with `H` on its recursive arm.
The [loop proof][limit] gives three distinct results.

- `simulation_iff` applies to any machine on the standard action
  signature satisfying the framed `SimHyp` with a common invariant and
  the stated support bounds. At that input, `c†` and `H;d†` agree
  **iff** possible divergence of the former implies possible divergence
  of the latter. Both finite-exit inclusions and reverse divergence
  already follow from the square and the typing and totality clauses.
- `lost_divergence` assumes these clauses on all frames and idempotence
  of H. If the *actual* handled loops differ, there must be a framed
  input where `c†` can diverge and `H;d†` cannot. The witness can use a
  different argument or frame. This is a necessary condition for
  separation in this class of machines.
- `cannot_separate` needs only precision and the printed premise in
  `Der`. The bit observer preserves possible divergence exactly
  (`divergence_iff`). [Nominal reflection][reflection] recovers the raw
  round typing. The simulation then gives `c† ≈ H;d†`. Prefix with H,
  absorb the double reset and append any handler. Thus the test accepts
  the actual loop equation. This gives no equality derivation.

A countermodel using this square must lose a possible infinite run **and**
validate a premise derived with the empty equation table. A positive proof
must avoid requiring total deterministic absorption on every precise footprint.

## Reproduce

The [clients][clients] check the local separation and compare the two
interpretations of the loop at the same contract.

```sh
root=Silmaril.SSA.StandardReset.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```

```lean
import Silmaril.SSA.StandardReset.Thms

open SSA.Ref SSA.StandardReset Silmaril.SSA.FixIgnores

example : EqLab K (hv triangle drop) drop M ∧
    ¬ Der (SSA.Std.specs ℕ) E (.eqLab K (hv triangle drop) drop M) :=
  separation

#print axioms SSA.StandardReset.separation
#print axioms SSA.StandardReset.no_total_absorption
#print axioms SSA.StandardReset.lost_divergence
#print axioms SSA.StandardReset.cannot_separate
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[token]: reset-separation.md
[cell]: reset-simulation.md
[reflection]: reset-reflection.md
[endpoints]: ../../../../Silmaril/SSA/AddressSimulation/Endpoints/Thms.lean
[defs]: ../../../../Silmaril/SSA/StandardReset/Defs.lean
[api]: ../../../../Silmaril/SSA/StandardReset/Thms.lean
[clients]: ../../../../Silmaril/SSA/StandardReset/Examples.lean
[triangle]: ../../../../Silmaril/Proofs/SSA/StandardReset/Triangle.lean
[induction]: ../../../../Silmaril/Proofs/SSA/StandardReset/Invariant.lean
[predicates]: ../../../../Silmaril/Proofs/SSA/StandardReset/Predicates.lean
[ghost]: ../../../../Silmaril/Proofs/SSA/StandardReset/Ghost.lean
[limit]: ../../../../Silmaril/Proofs/SSA/StandardReset/Limit.lean
