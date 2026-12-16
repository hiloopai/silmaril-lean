# Safety of SSA thread trees

**Neel Krishnaswami** wrote *ssa-v2*, including the machine, the thread
safety relations and the original proofs for annotated trees. This topic
extends the [pinned port](../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033`. The new proofs,
counterexamples and qualifications below concern K3f, h and i of
`notes/concurrent/theorems.md` and `notes/concurrent/proofs-safety.md`.
See also `notes/concurrent/model.md` §§5.6–5.7 and `notes/concurrent/lean.md` §5.
The annotated judgments and upstream proofs remain unchanged.

## Using the results

Import [`Silmaril.SSA.SafeTransfer.Thms`](Thms.lean). The declarations
extend `SSA.Machine`. [Definitions](Defs.lean) describe the extra hypotheses.
[Checked examples](Examples/Thms.lean) live in
`SSA.Machine.SafeTransfer.Examples`. Build both headers from the repository root.

```sh
lake build --wfail +Silmaril.SSA.SafeTransfer.Thms +Silmaril.SSA.SafeTransfer.Examples.Thms
```

The two choices in a judgment are independent. `SafeT` is the greatest
fixed point, `SafeTO α` is an ordinal stage of the least one, and `SafeTot`
is the union of the stages. The parameter `tot` controls the local
nonblocking and level obligations. The usual partial and total judgments
are `SafeT False` and `SafeTot True`.

## K3f · When does a base tree transfer?

Krishnaswami's `lean/SSA/Par/Safe.lean` checks the next step in every
frame. `lean/SSA/Thread/Embed.lean` proves `Safe.safeT` in partial mode.
`lean/SSA/Thread/SafeDTotLaws.lean` proves `Safe.safeDTot_op` for one action.
The notes explicitly identify the infinite-run issue with general total transfer.

Given `M.Safe {emp} D c h Q`, use `Safe.safeTot_iff`. The extra condition
`M.FramedProgress tot (D, c, h)` is necessary and sufficient.

- `FramedNext y x` takes an actual `M.StepN` avoiding the known names,
  extends those names by the supports the step exposes, and preserves its
  frame. The next step may use a different frame.
- `framedProgress_iff` splits the condition into accessibility of this
  successor relation and, when `tot` holds, `FramedLive` at every reachable
  configuration. That excludes bottom and an empty outcome set in any
  compatible frame. Base safety already excludes faults.
- `Safe.safeDTot` transfers to `Tree.thrF`. `Safe.safeTot` uses
  `SafeDTot.safeTot` and `Tree.forget_thrF` to transfer to `Tree.thr`.
  The supplied tokens and lockset are unchanged at return, and `framedPost`
  checks the original `Q` at the exit's known set.
- `SafeTot.framedProgress` recovers progress even with arbitrary thread
  postconditions. Cancellation identifies the owned successor in each frame.

`twice_total` transfers two nondeterministic draws and proves both returned
names are known. `spin_unfold`, `draw_enabled`, `spin_safe` and
`spin_not_total` exhibit an always-enabled infinite loop with a framed
self-step. It satisfies base safety for every postcondition. Total safety
fails even with unrestricted exits. No fairness assumption is used.

## K3h · Renaming

Use `SafeT.smul_iff`, `SafeTO.smul_iff` or `SafeTot.smul_iff` with an
equivariant machine and interpretation. `permutePost` sends exit values
forward and reads the original predicate at the inverse image of the known
set. The only requirement on the two level functions is
`lvl' (π • φ) = lvl φ`. Taking `lvl' φ = lvl (π⁻¹ • φ)` always works.
For an invariant level function, the corresponding `.smul` theorems allow
weaker target posts via `MovesPost`. Renaming preserves the ordinal stage.

Model §5.6 allows an arbitrary level function. To hold it fixed during
renaming requires care. In `join_at_level_zero` a level-one thread can
join a level-zero handle. When a permutation moves the distinguished name,
`same_level_map_fails` shows that the same level function puts the renamed
handle at level one, forbidding the join. `rename_level_map` restores safety.

## K3i · Keeping and forgetting names

`SafeT.names`, `SafeTO.names` and `SafeTot.names` strengthen both exit
posts with `supp part ⊆ known`. They need only this inclusion initially
and (W1), the support law for joined resources. Posts may read the known
set. Formula meanings, levels and the machine need no equivariance hypothesis here.

Forgetting initial names has an additional obstruction. In
`lean/SSA/Thread/Safe.lean`, the proof chooses a formula at `fork` or
`newlock`. Its names need not occur in the tree. In the annotated judgments
the formula occurs in the node, so the tree's support bounds its support.

- `forget_partial_false` and `forget_total_false` refute unrestricted
  shrinking for the unannotated judgment. The tree allocates a lock and
  returns its id. The post asks for another name in the exit part. With
  one known atom the formula stored in the cell can carry that atom.
  With none, only the fresh id can be known at return. The empty set
  supports the tree, initial part and posts. All formulas have the same
  precise meaning `{emp}`, even the available name-free formula.
- `SafeT.forget_names`, `SafeTO.forget_names` and `SafeTot.forget_names`
  shrink from any `E ⊇ D` to `D`, preserving the ordinal bound and
  strengthening both exits. Require (W1), equivariance with invariant
  levels, and that `D` supports the tree and name-independent posts and
  contains the part's names.
- The extra sufficient test is `Acts (SupportedChoice sem) c`. If the
  tree contains a fork, every formula must have empty support. If it
  contains a new lock, every part satisfying a formula must contain that
  formula's names. Other nodes impose no formula restriction. This test
  is conservative and need not be necessary for a particular safety proof.

`lock_forget` deposits a handle into a lock invariant with nonempty support
and drops arbitrary extra knowledge. `lock_rename` transports that handle
and the formula in the resulting cell together.

## Proof correspondence

The [transfer proof](../../Proofs/SSA/SafeTransfer/Total.lean) extends
Krishnaswami's one-action argument. The [renaming](../../Proofs/SSA/SafeTransfer/Rename.lean)
and [support](../../Proofs/SSA/SafeTransfer/Names.lean) proofs adapt his
case analysis in `lean/SSA/Thread/SafeDTotNames.lean` and use the public
lemmas of `lean/SSA/Thread/SafeDNames.lean`. Each new unfolding works for
coinduction and ordinal induction. For a private base step, move the larger
known set away from its private names. At allocation, keep the chosen
formula and split fixed while swapping fresh ids. These are laws for
individual thread judgments. Pool adequacy, scheduling and the other
[concurrent claims](../../../docs/projects/compilers/ssa-v2/concurrent.md)
have separate proofs or coverage entries.
