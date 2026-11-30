# Checked ground DPLL(T)

Import `Silmaril.Logic.Smt.DPLLT.Calculus.Thms`. The input is a finite
`AtomMap` and a list of typed clauses. `Derivation oracle F σ result` checks
a proof tree for the clauses `F` under the signed trail `σ`. A backtrack node
requires a refutation of the first polarity and continues at the same parent
with the opposite polarity. A clause added by `learn` is available in that
node's subtree. `TheoryOracle.valid_blockingClause` licenses the blocking
clause of a refuted theory core.

The theory interface consumes a trail and returns an optional UFLIA
institution certificate for `trailTheory σ`. A SAT leaf checks CNF evaluation
and trail agreement for a Boolean assignment realized by the returned model.
`Derivation.sound` gives the semantics of either outcome, and
`Derivation.unsat` and `Derivation.sat_model` expose the two conclusions.
`complete` and `unsat_iff` assume the theory oracle returns a certificate
on every total trail. The proof enumerates the indices with `List.finRange`.

## Executable search increment

A search entry point can return `Option (CheckedResult oracle F [])`.
Initialize a list of candidate indices with `List.finRange` and maintain
coverage of every fresh index. Use these steps to build a baseline policy.

1. Scan for a falsified clause and produce `Derivation.clauseConflict` when
   the check succeeds.
2. Drop assigned indices from the candidate list. On a fresh index, try the
   positive literal first. A checked model gives `decideSat`. After a checked
   refutation, recurse on the opposite literal and use `backtrack` to combine
   the results. An unanswered branch may return `none`. Both child calls use
   the tail of the candidate list, which gives the termination measure.
3. At an exhausted list, query the theory oracle. A negative certificate
   yields `theoryConflict`. For a model certificate, read a Boolean assignment
   from the total trail and use the certificate's trail satisfaction to prove
   `Realizes`. Evaluate the finite CNF on that assignment. On success, emit
   `model`. On a false clause, total coverage and trail agreement supply a
   `clauseConflict` check. An oracle returning `none` gives `none`.
4. Add unit and certified theory propagation by removing each propagated
   index from the candidate list before recursing. An UNSAT-only policy may
   return `none` at a satisfying leaf.

Run the checked rule and outcome fixtures with:

```sh
lake build --wfail +Silmaril.Logic.Smt.DPLLT.Calculus.Tests
```
