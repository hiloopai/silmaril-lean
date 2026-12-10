# Auditing exact LetParIter equations on canonical SC lowering

The audit found no candidate that both inhabits the exact proof-relevant
`LetParIter.Equiv false` relation and distinguishes the two canonical
`lower` machines. The checked boundary is that **every generated equation
has equal completed projections**, at all typed environments. Any
counterexample must distinguish a productive prefix family or a visible
prefix with an infinite silent tail. Preservation of those observations
for all equations remains open.
[Equation constructors][equations] · [Canonical lowering][lower] · [Checked boundary][boundary]

## Purity and the guarded constructors

Both the parallel and native `Pure false` judgments exclude `iter`, and
the only SC instruction admitted is `identity`. Loads and stores are
visible even when the stores on the edge agree. `pure_lower_budget` checks
that every control for a pure operand either returns or can take a silent
step, and every step is silent and strictly decreases a natural rank. The
bound on that rank is independent of the free and bound environments.
Thus an actual guarded operand cannot block or supply an infinite run,
even if it contains parallel pairing. The embedded native guard inherits
this result. A closed loop that feeds unit back forever has empty-prefix
silent divergence under canonical lowering and fails both purity guards.
[SC signature][sc] · [Purity proof][pure] · [Closed loop][regression]

| Constructor | Candidate and audit result |
| --- | --- |
| `map` | An early tail on one side might run while the other side is blocked or diverges. Both tails have a bounded number of silent steps and use their branch's result in the same environment on each endpoint. The two effectful prefixes can still be scheduled in either order. An infinite witness must take infinitely many steps in at least one of those prefixes. |
| `purePair` | Changing parallel to sequential would group visible steps or serialize a diverging branch if those were admitted. Both operands are bounded, silent and store-independent, and both must return to obtain a pair. |
| `letBeta`, native `letBeta`, `bsubst` | Dropping the closed silent loop under a dead binder, or copying a load into two uses, needs a purity witness. The guard rejects both. Binder uses can repeat a bounded silent evaluation of the same value in the same environment, including uses inside iteration. Any infinite series of uses also requires repeated steps of the enclosing computation. |
| `parCaseLeft`, `parCaseRight` | A peer could run before branch selection on the parallel-of-case endpoint. The scrutinee takes finitely many silent steps and selects a branch from the original environment. On the case-of-parallel endpoint the peer can take those same steps after selection, with the selected branch paused. The peer occurs in both branch texts and runs in just the selected branch. |
| `iterUniformity`, native `iterUniformity` | A partial or effectful state map could kill a run while entering feedback or enable a store-dependent difference while moving across a body. The map is bounded, silent and store-independent. The typed square has a generated proof in the original state environment and must match the candidate on every reachable state. The checked purity result rules out a counterexample in the map itself. Preservation through repeated uses of a related square remains a proof obligation. |

## Native proof-relevant constructor audit

`LetParIter.Equiv.native` takes a `TypedEquiv.Deriv` witness at the exact
`nativeTyping` endpoints. The 33 constructors of that witness determine which native schemes can
enter the generated relation. The table records an evaluation-order and
control audit. The closed checked case is marked in the table.
[Native constructors][native] · [Native injection][equations]

| Constructors | Evaluation and feedback audit |
| --- | --- |
| `refl`, `symm`, `trans` | These use identical or already-related exact derivations; transitivity shares the middle typing evidence. |
| `sub` | Applies the same subtype witness to the results of the two related operands. Exact native endpoints embed without subsumption. Subsumption inside a witness acts on a returned value; SC coercion to unit still requires evaluation of the operand. |
| `op`, `let₁`, `pair`, `let₂`, `inl`, `inr`, `case`, `abort`, `iter` | Congruences use the existing operand order. In particular `pair` is sequential and `iter` calls its related body again after a continue result. A counterexample via these rules would require loss of contextuality of the property proved for their premises. |
| `letBeta` | A pure operand may be discarded or copied. The guard excludes SC effects, blocking and silent feedback as above. |
| `letEta`, `unitEta`, `pairEta`, `caseEta` | The operand runs once in each form. The extra work reads a bound value, returns unit, repacks a pair, or reinjects the selected summand. For `unitEta`, an exact closed native witness checks identical completed projections and empty-prefix silent divergence on both canonical machines. |
| `pairBeta` | Both evaluate the left operand, the lifted right operand, and then the body. The lift keeps the right operand independent of the newly bound value. Each operand runs once. |
| `caseBetaL`, `caseBetaR` | The injected payload still runs before the selected branch. The other branch was already unreachable from that injection. |
| `bindOp`, `bindLet`, `bindLetPair`, `bindPair`, `bindCase` | Each changes dispatch and binder placement. In particular `bindOp` runs the argument, then the opcode, then the continuation in both forms. In `bindLetPair` the order is the source pair, the destructuring body, then the continuation. |
| `bindLetCase` | The continuation appears in both branch texts. Only the selected branch evaluates it, after the branch computation returns. |
| `emptyInitial` | The shared empty operand may run effects, block or diverge. It cannot supply a value to the abort continuation, so the two different tails cannot be reached. |
| `iterFixpoint`, `iterBind` | Each runs the same seed once. The unfold places the first body in a case, and the bind introduces a value-only seed for the inner iterator. The same body runs at the same state after each feedback. |
| `iterNaturality` | The continuation runs once on the first exit result. If the original body keeps feeding back or blocks, the continuation is never entered. If the continuation diverges after exit, it does so outside the loop on one side and inside the left result branch on the other. |
| `iterCodiagonal` | An inner right result restarts the inner body. An inner left carrying an outer right restarts the same body after the outer dispatch. Lifting keeps the body independent of the extra outer state binder. The flattened case sends both to the same next state, and an inner left carrying an outer left returns the same final result. Both routes take finitely many administrative steps between consecutive body entries. An infinite chain of continue results still has a feedback step on both sides. |
| `iterUniformity` | The pure state change and typed square are the same obligations described above. |

The remaining outer structural rewrites `swap` and `assoc` preserve the
choice of a single enabled branch at each scheduler step. Their extra
work rearranges returned values after the join. The parallel unit laws
carry a returned unit in one branch and project the peer's return after
the join. Outer `letEta`, `iterFixpoint` and `iterBind` have the dispatch
analysis above. Renaming and exact congruence still require transport
proofs. The existing inventory details what has been checked for individual
direct presentations. [Generator inventory][inventory]

## Proof obligation

Prove a relation on typed control states that matches visible edges under
arbitrary intervening peer steps at the same store and matches return
values at continuations. Its finite silent matching must prevent an
infinite execution from being matched by a finite one. Use the purity
budget for movable guard evaluations. For feedback, account separately
for divergence within a body invocation and an infinite series of
completed continue invocations. The uniformity induction needs the
relation for the typed square at each related state, and codiagonal needs
to match both continue routes and the exit route. Equal isolated whole
observations are too weak a premise for parallel contextuality.
[Parallel context boundary][contexts]

## Reproduction

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Axioms'
git diff --check
```

The audit uses canonical lowering from [#5727][5727], merged at
`4b4750965287cb90fe50a4d1459479b5ee7b7b3f`, and the constructor inventory
from [#5745][5745], merged at `25e0ed7bea58772827114fea0d16f586994b30a8`.
The Lean, Mathlib and CSLib pins come from the root manifests.
[Toolchain][toolchain] · [Dependency manifest][manifest]

[equations]: ../../../Silmaril/SSA/Isotope/LetParIter/Equations/Defs.lean
[lower]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Lowering/Defs.lean
[boundary]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Obstruction/Thms.lean
[sc]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Defs.lean
[pure]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Obstruction/Pure.lean
[regression]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Obstruction/Regression.lean
[native]: ../../../Silmaril/Raw/SSA/Isotope/LetIter/ProofRelevant/LocallyNameless/TypedEquiv.lean
[inventory]: brookes-letpariter-generators.md
[contexts]: brookes-parallel-contexts.md
[5727]: https://github.com/hiloopai/silmaril-lean/pull/5727
[5745]: https://github.com/hiloopai/silmaril-lean/pull/5745
[toolchain]: ../../../lean-toolchain
[manifest]: ../../../lake-manifest.json
