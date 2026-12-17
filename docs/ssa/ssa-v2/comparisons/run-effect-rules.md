# Proving typing and equality together on SC runs

A region can use an effect obtained **from a thread equation** in a
later sequencing, feedback or fork rule. To justify this recursively,
interpret all four judgments together. Partial triples require
validity on runs. Total triples retain total SC safety. Both flags
of an equation compare pools on runs in both directions. Effects
check destination tags and the tree predicate.

For a derivation of the [published standard heap rules][standard],
all four conclusions already hold unconditionally. This page starts
from **semantic premises on runs**. It gives sufficient conditions for
each step, including when its premises were obtained by new rules.

## Sources and scope

[Neel Krishnaswami][credit] designed *ssa-v2* and wrote the original
calculi, models and proofs. See `notes/concurrent/theorems.md` T4 and
`notes/concurrent/invariant-safety.md` §6 (M3) and §§7.1, 7.3, 7.9–7.10. The
[revised rules][syntax] are at `aec6fb553e800aebde68380dab7b86ef6da49fba`.
We use his [run effects][effects], typing and equality rules, including
`SC/Conc/EqCongRuns` and [`SC/Thread/PoolUnifEqRuns`][uniform].

At `85c8a51549491e30ec0193ed6b5333229ba071b8`, Krishnaswami's
[`SC/Conc/SoundOrder`](krishnaswami-effect-gen.md) proves the effect clause of typings given
`DetSeq`, `DetLoop`, exclusion of `roInv` and one-way comparison
for derivable inner equations when effect transfer is enabled.
His `EffOrderGen` and `EffOrderFix` supply generator and loop rules.
At `da05da6f8d7475cbe0d10f7d96104f91d302e04c` he also proves
`NbR.acquireFull` for the tree. His [inner comparison proof](krishnaswami-eq-false-order.md) at
`6b3366834d34a53b474adca390c61f152ba427fc` supplies the two inner
comparisons under the earlier calculus's soundness assumptions.
At `16966ba38a52ddd4a18bec18a22e764e6636092a`, his
`CDerOn.soundInRuns` uses validity and equality on runs with the
segment effects `Es`. Its transfer cases require `KeepsEff Es`.

**Krishnaswami proves simultaneous soundness** at
`91606423ed9193770e48350c67aa21fd6071f21c` in
`SC/Conc/SoundRunsOrder` (refinement §4.15). His proof is
parametric in the safety and equality models. At SC pools it asks
for model-wide `DetSeq` and `DetLoop`. Enabled rules also require
satisfaction of the laws, deterministic choice soundness,
unrestricted uniformity or total invariant preservation.

Silmaril's [simultaneous induction][der] and [additional rules][extra]
date from 17 December 2026. They specialize to SC and check individual applications, adapting `soundIn`,
keeping `RunOrder.Ref.CStep` and the exchange of frames in the
lifted operation specifications. They never recover thread-by-thread
safety from partial validity. [`author_iff`][bridge] identifies the
interpretation of typings with `CJudg.SafeRuns ∧ CJudg.EffR`.
At an equation `author` gives both endpoint triples. [`Meaning`][meaning]
also includes the comparison itself.

## Which instances need a proof?

The model assumptions are W1, equivariance, no invention, locality of
base actions, nonempty success sets (I0), valid specifications and
valid action effects. I0 allows faults and waits at thread operations.

| Rule | Additional sufficient condition in [`Guard`][guards] |
| --- | --- |
| Action, fresh action, observation, stoup-let, both feedback rules | Only a determinacy promise **without** read-only needs extra composition. Check the actual pair of trees and, for feedback, the body at inhabited entries. A read-only bound suffices for all three tree predicates. Every promised destination tag is still checked. |
| `roInv` | In partial mode the rule already requires a lockset-free invariant. In total mode [`total_invariant`][inv] requires that any first-segment end from a subpart of an admitted input is a return with unchanged world. This keeps the original lockset and permits lockset-sensitive assertions. |
| `det` | The upper region is local, or no reachable observer endpoint admits autonomous divergence. [`progress_iff`][choice] proves the latter equivalent to open totality **given nonblocking**. Marked infinite interaction is allowed. |
| `law` | Prove [agreement of supported base prefixes][prefixes] followed by a common continuation, or a [tree law][threads] at the trivial result post. The induction supplies both typed endpoints. |
| `fixUnif` | Supply uniformity of the SC pool model on runs. The name-preserving `fixUnifN` needs no extra test. |

All other rules, including the two original `eqEffect` rules and
the ten action and thread congruences, have no extra test.
[`regionSeq_of_tags` and `labelSeq_of_tags`][simple] discharge the
composition tests from `det → ro`. Alternatively, [`DetSeq.bindLaw`][seq]
and [`iter_det`][laws] specialize the author's model-wide hypotheses.
On the standard heap `DetSeq.standard_bindLaw .det` discharges
every sequencing test, including for writes. Feedback requires
its own proof. Given both laws, `admissible_of_laws` leaves only
the four other rows to check.
Nonblocking feedback uses Krishnaswami's `NbR.dagger` with the
returned part's support in the invariant.

### Whole-lock acquisition and total invariance

Krishnaswami’s §7.12(4), (6) and (7) at
`26b65f27bbb41acd9277548fd81c824699bcaaa2` propose a change to
the algebra and the transfer and invariant rules. [`Judgment.acquire1`][acquire]
proves the requested `CEffRegR` implication. It needs only the
continuation's effect clause at the held cell and invariant, with
the frame unchanged. The reservation grows by the support of
the invariant resource. The result promises `Fx.nbOnly.both δ`.
There is no additional safety or determinacy premise. The
[whole-share test][share] explains the restriction to share one.
The client checks the proposed standard grades satisfy (F7),
`Fx.nbOnly.le Fx.none`. The original algebra is unchanged.

In partial mode the invariant rule has its original lockset
condition. The [typed counterexample (G1)][g1] explains the extra
test on total invariance when admitting outer effect transfer.

## Choosing an entry point

- `sound_step` takes the original step, its test and the semantic
  judgments at its premises. `sound` applies to `CDerOn` when
  permitted instances with derivable premises pass the tests.
- `sound_checked` checks only the instances in one proof. `erase`
  removes the checks and gives the original `CDerOn`.
- `extend` embeds such a proof in `ExtendedOn`. The added
  `subReg` and `subLab` implement §6 (M3) in partial mode.
  Supply an equation at either flag and the donor's type. The donor
  may have a different output stoup. No prior typing of the receiver
  is required.
- The added `eqEffectReg` and `eqEffectLab` with flag `true` in
  **total** mode keep the receiver's own total typing. Label input
  sets must agree after removing tags. The whole-lock rule keeps
  the total level check and intersects the nonblocking generator
  with the continuation. `sound_extended` validates arbitrary
  nesting of these rules.

In each case the equation conclusion supplies [T4 and contextual
transfer][standard]. There is no assumed preservation of segment
predicates and no converse from a run effect to a test at external
cuts. The extension does not claim derivability in the frozen syntax.
The tests above are sufficient. The theorem does not assert model-wide
determinacy composition or unrestricted semantic uniformity.

### A shortcut for the frozen syntax

If primitive axioms hold at a type on valid endpoints,
[`sound_inner`][inner] gives every typing and every flag-false
equation with **no** rule-specific conditions. It uses the original
segment interpretation and (E5). `sound_of_inner` uses this result
within the induction. Only `law`, `det` and `fixUnif` at flag
`true` need per-instance tests. The shortcut relies on derivability
in the original syntax. It does not apply to `ExtendedOn`.

## Labels inside a program

The [region rule][standard] uses Krishnaswami’s `regHoles`.
For labels, Silmaril’s [adapter][labdefs] passes the environment,
incoming value and obligation token to a single kind of hole.
Only the environment and incoming value can carry names.
[`Label.valid_iff` and `Label.le_iff`][lab] identify validity and
order for the fillings with the pointwise conditions on the label.

`Label.holed` substitutes a label equation throughout any
`Pool.HoledRuns` program with those hole types, preserving both
program posts. With an empty stop post, `Label.context_iff` transfers
the entire program’s exit tags and tree predicate. For an arbitrary
stop post, `Label.context_nb_iff` transfers nonblocking at that post.
The result concerns the typed hole grammar.

## Check the examples

The [client][client] discharges the standard sequencing tests, recovers all three predicates at fork/join and
uses them at a different output stoup, then sequences the program. It also derives nonblocking fork/detach
and whole acquisition, uses a read with a weakened residual frame,
and checks both invariant modes. At a label it imports the donor’s
tags while retaining the receiver’s total mode. A nonblocking
feedback loop denotes bottom. Nonblocking alone does not
guarantee a return.

```lean
module
import Silmaril.SSA.RunEffectRules.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC.Std SSA.RunEffects.Judgment

example {Ax : CAx (thr ℕ)} {j : CJudg (thr ℕ) (eff ℕ)}
    (d : ExtendedOn (specs ℕ) (eff ℕ) Ax (fun _ _ => True) j) :
    j.SafeRuns ∧ j.EffR :=
  author (sound_extended SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 not_blocked specs_valid (eff_actValid ℕ) d)
```

```sh
lake build --wfail +Silmaril.SSA.RunEffectRules.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms +Silmaril.SSA.RunEffects.ReservedLock.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/Rules.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffectRules.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffectRules
make check CHECK_TARGETS='+Silmaril.SSA.RunEffectRules.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[standard]: run-effect-sound.md
[syntax]: ../krishnaswami-run-order.md
[effects]: ../krishnaswami-run-effects.md
[der]: ../../../../Silmaril/SSA/RunEffectRules/Derivation/Thms.lean
[inner]: ../../../../Silmaril/SSA/RunEffectRules/Inner/Thms.lean
[guards]: ../../../../Silmaril/SSA/RunEffectRules/Derivation/Defs.lean
[bridge]: ../../../../Silmaril/SSA/RunEffectRules/Author/Thms.lean
[meaning]: ../../../../Silmaril/SSA/RunEffectSound/Defs.lean
[extra]: ../../../../Silmaril/SSA/RunEffectRules/Extended/Defs.lean
[inv]: ../../../../Silmaril/SSA/RunEffectRules/Invariance/Thms.lean
[choice]: ../../../../Silmaril/SSA/RunEffectRules/Choice/Thms.lean
[prefixes]: run-cong-choice.md
[threads]: run-cong-thread-laws.md
[uniform]: krishnaswami-fix-unif-runs.md
[simple]: ../../../../Silmaril/SSA/RunEffectRules/Guards/Thms.lean
[seq]: ../deterministic-sequencing.md
[acquire]: ../../../../Silmaril/SSA/RunEffectRules/Acquire/Thms.lean
[share]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Compatibility/Thms.lean
[g1]: total-invariant-on-runs.md
[laws]: ../../../../Silmaril/SSA/RunEffectRules/Nonblocking/Thms.lean
[labdefs]: ../../../../Silmaril/SSA/RunEffectRules/LabelContext/Defs.lean
[lab]: ../../../../Silmaril/SSA/RunEffectRules/LabelContext/Thms.lean
[client]: ../../../../tests/ssa/run-effects/Rules.lean
