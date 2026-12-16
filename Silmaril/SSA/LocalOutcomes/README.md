# Locality and independence of region outcomes

**Neel Krishnaswami** wrote *ssa-v2*, its Lean semantics and the arguments in
*λ_lab with assertions: the theory* and *λ_lab with assertions: the proofs*.
This topic supplies new Lean proofs of M12 and M8 over his
[publicly attributed port](../../../NOTICES/KrishnaswamiSSA/README.md).
The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
The pinned port is unchanged. Krishnaswami credits Calcagno, O'Hearn and Yang,
*Local Action and Abstract Separation Logic* (2007), for the local action
conditions, and Pitts, *Nominal Sets* (2013), for the theory of names.

Import [`Silmaril.SSA.LocalOutcomes.Thms`](Thms.lean).
The declarations below are in `SSA.LocalOutcomes`. The source paths are
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md`.

## What the theorems say

| Source | Public API | Guarantee |
| --- | --- | --- |
| Theory §0.5, (I9) | [`I9`](Typing/Defs.lean), [`local_action`, `i9_of_localAct`](Generators/Thms.lean) | Exact equality of step sets under framing and compatibility of every representative avoiding the frame, on the specified precondition. |
| Theory §6.4, M12 | [`m12`, `region`, `label`](Typing/Thms.lean) | Every environment and owned state satisfying the precondition has a nonempty outcome set. Framing preserves possible divergence and adds the frame to exactly the nominal exits. Determinism gives a singleton. Total mode excludes divergence. |
| Theory §§6.5, 8.2, M8 | [`m8`, `eqReg_of_local`](Regions/Thms.lean) | Both orders of the two nested stoup bindings satisfy the common triple and agree in every frame over `(P₁ ∗ P₂) ∗ F`. `Ren.swap` preserves the argument positions in the common continuation. |

The typing results take the hypotheses of
[`Ref.Der.sound`](../Krishnaswami/Ref/Sound/Thms.lean) and (I9).
The machine is equivariant and invents no free names. The support of a
join is the union of the supports (W1). The state model also satisfies
[compatibility under fresh renaming (W2)](../Krishnaswami/Ghost/Total/Defs.lean).
The action specifications and the signature's region axioms must be valid.
The extra step law (I9) is required only at a specification precondition,
including its ghost parameter. It is proved for the standard heap model
with any valid specifications in `standard_i9`.

The premise `𝓔.pred .nb ε` is the effect condition in the theory.
It excludes the inhale and parallel generators. The induction handles
effect changes by equality, so it does not require a syntax scan for
inhale. Following §6.6, each label has its own effect. At a stoup binding
or loop the sound typing supplies a triple restricted to exits with
`nb`. At a total loop the union over the variant indices suffices for
locality. M8 uses `nb` only for the two prefixes. It imposes no
pairwise action independence, scheduler, determinism or termination
requirement on them.

## Reading and reusing the semantics

[Krishnaswami's `Machine.out`](../Krishnaswami/Run/Defs/Defs.lean) gives
a fault priority over every other observation.

| Observation | Meaning |
| --- | --- |
| Outer `none` | Some run faults. |
| `some ∅` | No fault, exit or divergence. A blocked branch contributes no outcome. |
| `none ∈ O` when `out = some O` | A run reaches bottom or continues infinitely. |
| `some (Res.mk B (x, w')) ∈ O` | A run exits with the indicated value and heap up to renaming bound names. |

An exit and divergence can coexist. `out` does not record multiplicity or
whether another branch blocked. The syntax constructor `RTm.abort` eliminates
a pure value of the empty type. No environment supplies such a value.

- [`tensor`, `Fits`, `Framed`](Defs.lean) express the set equation.
  [`localAt_iff_framed`, `changeFrame`, `move`](Framing/Thms.lean)
  connect it to exchanging two frames. A representative need not itself
  come from a run. Renaming fixes both frames and carries the owned part.
- [`local_bind`](Composition/Thms.lean) and
  [`local_dagger`](Iteration/Thms.lean) use a supported triple for
  composition. The loop proof uses induction on exiting rounds and
  coinduction on diverging rounds. In the latter case a permutation
  carries the entire remaining run.
- [`commute`](Independence/Thms.lean) works directly on supported trees.
  In addition to equivariance, no-invention and W1, it needs locality
  and at least one possible outcome on each owned part. The continuation
  can even fault. Nonemptiness lets a prefix that diverges move behind
  the other prefix. Freshness for the second value follows by bounding
  the support of its outcome on its own part.

## Checked examples and limits

[Examples](Examples/Thms.lean) use the original standard and heap machines.

- `alloc_alloc` exchanges two allocations before a continuation using both addresses.
- `choice_may_diverge` gives a local computation with both a return and divergence.
- `block_diverge` distinguishes empty outcomes, divergence and a fault.
  Two local prefixes can fail to commute when one has no outcome.
- `havoc_not_framed` and `havoc_free` reuse the two-cell example in
  [`Model.InhalePar`](../Krishnaswami/Model/InhalePar/Thms.lean).
  With distinct keys, havoc then free gives one final heap. Free then
  havoc gives two. Both orders run. The extra heap conflicts with the
  original frame.

The conclusion is semantic equality, `Ref.EqReg`. Deriving a syntactic
commutation rule, replacing (I9) by (I3) alone, and finding an independent
criterion for local inhale remain open here (§8.2). This topic does not
construct a heap monad or classify other state models satisfying W2.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.LocalOutcomes.Thms +Silmaril.SSA.LocalOutcomes.Examples.Thms
make check-source CHECK_TARGETS='+Silmaril.SSA.LocalOutcomes.Thms +Silmaril.SSA.LocalOutcomes.Examples.Thms'
```
