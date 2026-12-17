# Sequencing and iteration through a clean solo return

[**Neel Krishnaswami**][credit] proposed (T4) and (T5) in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14. At
`7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a` a prefix could satisfy the replay
condition vacuously because a child was waiting for the continuation to
release a lock. Krishnaswami independently identified this obstruction
and revised the condition in (H7) at
`eeb02c8ddbaf9f1044e4d16e05d08fde39321044`. It concerns the composition
argument, leaving the separate converse (C) intact.

The proofs below are independent Silmaril work dated 17 December 2026.
They use Krishnaswami's SC pool, observation order, simulations and
run-validity rules. See the [two predicates][pred] for the historical
`DetThru` and revised `DetThruDone`.

## Use the rules

Import [`Silmaril.SSA.DeterministicDoneBind.Thms`][api]. In `SSA.Pool` or
`SSA.SC.Pool`, both rules return `DetThruDone`. At every fitting named
start, **(a)** an interactive empty endpoint implies a solo return with
the starting table, thread id and run token. **(b)** every specified such
solo return reproduces the start's observations with the original observer.
The [clients][client] extract (a) for a sequence, recover replay at an
arbitrary solo empty loop endpoint and apply (T5) to an entry and a
body function provably unsupported by the starting names.

| Rule | Hypotheses specific to the program |
| --- | --- |
| [(T4) `DetThruDone.seq`][seq] | Run validity of the prefix for `Mid` and of the bind. The prefix and the continuation at each supported result and part in `Mid K` for `K ⊇ D` satisfy `DetThruDone`. No support assumption on the continuation function. |
| [(T5) `DetThruDone.loop`][direct] | An entry in `J D` and run validity of the initial loop. At every entry of `J K` for `K ⊇ D`, the body is valid and satisfies `DetThruDone`. No support assumption on the entry index or body function. |
| [(T5) `DetThruDone.dagger`][loop] | A body function supported by `sd ⊆ D` and a supported entry in `J D`. Check the body premises at supported indices of `J K` for `K ⊇ sd`, as in [`DetR.loop`][det]. Loop validity follows. |

All three use W1 for the separation algebra, persistence of base actions,
equivariance of the machine and assertion semantics, and no invention.
The stop post is empty. The loop body may exit on the left and must
reestablish `J` on the right. Run validity includes support of the
individual tree being checked. None of these rules needs I0, totality,
a monotone invariant or deterministic action results.

## Where the argument changes

* [`DoneBind.prefix_exists` and `prefix_shows`][prefix] use a resuming
  observer to find a clean prefix and replay the bind from its continuation.
  They never split a schedule into two consecutive solo runs.
  [`end_merge`][transport] needs equality after renaming only at empty
  pools. Divergence tests halt the observer on the orbit of a state.
  Marked infinite runs use the split and merge simulations directly.
* [`advance`][advance] keeps the exact reservation of the clean prefix.
  [`prescribed`][anchor] uses one common return with the original observer
  and with moves disabled. The latter comparison aligns that return with
  the caller's endpoint up to renaming. The former recovers the observations.
* [`localize`][seq] replaces a continuation by bottom on orbits where it
  fails to respect renaming. Support of the prefix and bind ensures by
  tree bisimulation that the bind is unchanged.
* [`of_cut_end`][loop] bounds the number of rounds using a finite
  interactive end. The finite and full loop use the **same** clean body
  return. Only the finite witness decreases. Both comparisons, including
  infinite runs, are for the full loop.

### Arbitrary body functions

Finite round unfoldings need not come with support at the start.
[`of_depth_end`][direct] instead bounds the action depth of an ending
run. [`finite_depth`][depth] generalizes Krishnaswami's finite pool
simulation to count **every** action, including base actions, in each
thread. `Tree.dagger_ne_bot` skips finitely many immediate right returns.
Each one reestablishes the invariant by the return postcondition.

At an active round, `end_bounded_tail` moves a bound of `n + 1`
to the continuation with a bound of `n`. `sound_bounded_tail`
preserves soundness at that start. An ending continuation cannot be
one of the orbits replaced by bottom by `localize`. The proof thus
recovers the original continuation and recurses on the smaller bound.
[`advance_sound`][advance] carries soundness and both comparisons along
the **unbounded** run. No validity premise for loops at later entries is
needed.

## Reproduce

```sh
p=Silmaril.SSA.DeterministicDoneBind.Thms
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$p +Silmaril.SSA.DeterministicThrough.Clean.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/DeterministicDoneBind.lean"
lake env lean --run "$d/ClosureAudit.lean" 0 DeterministicDoneBind
lake env leanchecker --fresh "$p"
node "$d/check_docs.cjs"
```

The audit counts third-level source topics separately. This independent
extension has none. It checks all public and proof modules under the root.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[pred]: deterministic-through.md
[api]: ../../../../Silmaril/SSA/DeterministicDoneBind/Thms.lean
[seq]: ../../../../Silmaril/SSA/DeterministicDoneBind/Localize/Thms.lean
[loop]: ../../../../Silmaril/SSA/DeterministicDoneBind/Iter/Thms.lean
[direct]: ../../../../Silmaril/SSA/DeterministicDoneBind/Loop/Thms.lean
[depth]: ../../../../Silmaril/SSA/DeterministicDoneBind/Depth/Thms.lean
[det]: ../../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffR/Defs.lean
[client]: ../../../../tests/ssa/krishnaswami/DeterministicDoneBind.lean
[prefix]: ../../../../Silmaril/SSA/DeterministicDoneBind/Prefix/Thms.lean
[transport]: ../../../../Silmaril/SSA/DeterministicDoneBind/Replay/Thms.lean
[advance]: ../../../../Silmaril/SSA/DeterministicDoneBind/Bind/Thms.lean
[anchor]: ../../../../Silmaril/SSA/DeterministicDoneBind/Anchor/Thms.lean
