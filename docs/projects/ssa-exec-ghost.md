# Executability and ghost erasure in concurrent SSA

**Neel Krishnaswami** designed the calculus and proved the underlying machine
and pool theory in *ssa-v2*. See the [notice](../../NOTICES/KrishnaswamiSSA/README.md)
for permission and provenance. The library at
`80df7eaef18731316a51ccf036a32b6eb662b033` is unchanged.
Decision 45 in `notes/concurrent/ghost.md` at
`28edfc9acf0684441d624c08194b6a8cd73782f1` distinguishes observations from
specification actions. The implementations, counterexample and proofs here are
new Silmaril work in namespace `SSA.ExecGhost`.

## Choice and read-only effects

[Choice](../../Silmaril/SSA/ExecGhost/Choice/Thms.lean) extends any
`SSA.ActSig` and `SSA.Machine` by an ordinary action `flip : 1 → 1 + 1`.
`runnable` excludes its kind. `flip_step` characterizes every representative
of every step, including the empty set of private names and unchanged state.

* `duplicate_counterexample` distinguishes two calls returning a pair from
  one call returning its result twice. The pair of opposite injections can
  occur only in the first program.
* Use the second reading proposed in decision 45. Exclude flip from `ro`.
  In `lean/SSA/Run/Behave.lean`, `Machine.Ro.det` already gives determinism.
  `flip_not_det` and `flip_not_ro` require a nonempty precondition.
  `flip_not_psiRo` refutes the concurrent reading in
  `lean/SSA/Thread/PsiRo.lean` at every part and name set for an equivariant
  base machine. Agreement with bottom forbids exits. Agreement with one
  return forces the two injections to coincide.
* `shows_choose` gives the union of the two branches for exits, faults,
  blocking and divergence. `flip_discard`, `flip_swap` and `flip_assoc`
  follow for finitely supported branches, in every starting state.
  These are sequential may-observations. They do not assert open-pool
  contextual equivalence or a new rule of the pinned calculus.

Build with `lake build --wfail +Silmaril.SSA.ExecGhost.Choice.Thms`.
