# Total silent SC substitution images

Import [`Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms`][transport].
The theorem `lower_pure` proves that a typed SC term satisfying
`Parallel.Pure (⊥ : Bool)` lowers to a machine with a `SilentReturn`
certificate at every free and bound environment. The certificate fixes
the returned value and the number of steps. Every intermediate control
has an enabled step, every outgoing step is silent and spends one unit
of the budget, and the final control returns the prescribed value.
This is independent of the starting store and the order of parallel steps.
In this SC signature, identity is the only pure instruction. The
`Parallel.Pure` grammar excludes feedback, even a loop with a silent body.

- `SilentReturn.noInfinite` rules out infinite runs from a certified control.
- `SilentReturn.completed` identifies its completed open words with an
  ordinary Brookes return.
- `SilentReturn.observationsLE` compares two certified machines, in either
  direction, at the same result. This applies to a substitution image
  and its immediate value considered as separate machines.
- `lower_bsubst_returning` proves equality of the entire canonical
  machines when every substitution image lowers to `Lowered.returning`
  its corresponding bound-environment value.
- `completed_lower_bsubst` extends the substitution equation to images
  with a `SilentReturn` certificate at their corresponding values, for
  all completed open words and typed results.
- `completed_lower_letBeta` gives the same finite observation equality
  between canonical lowering of a let and of its instantiated body, under
  a `SilentReturn` certificate for the right-hand side.

A variable returns immediately. Instantiating it with the pure term
`let₁ unit unit` produces a canonical entry that must first take a
silent dispatch, so the two `Lowered` values differ.

The [consumer regression][regression] checks a parallel identity,
a let-beta body with a load and store, immediate substitution under
a binder, a silent dispatch with different canonical machines, and a
loop rejected by `Parallel.Pure`. The [audit][audit] checks the
transitive axioms of the public statements and all five regressions.
The audit imports the regression module, so the same Lake target
covers both in scoped and full CI.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Axioms'
```

## Raw divergence

Import [`Transport.Substitution.Simulation.Thms`][raw] for substitution
and the shared [contextual relation][contextual]. Given the
value of each substitution image, use `lower_bsubst_pullValue` to
compare the substituted body with the original body at `pullValue v`.
The premise gives a bilateral ranked simulation between each image
and the immediate return of its value at the supplied environments.
An environment-uniform image proof can be applied at those arguments.
`lower_bsubst_mutuallySimulates_of` accepts the same simulations when
the source bound environment has already been constructed.

`lower_bsubst_mutuallySimulates` derives the image simulations from
total silent certificates. `lower_bsubst_pure` obtains both the values
and certificates from syntactically pure images. In all cases the body
may contain effects, parallel scheduling, and feedback.
`lower_letBeta_mutuallySimulates` uses a certificate for the
right-hand side. The theorem `lower_letBeta_pure` uses the syntactic
purity guard on the exact generated equation.

`Lowered.MutuallySimulates.observations` gives both inclusions of
completed open words, productive raw prefix families, and raw silent
divergence. The simulations preserve each literal visible label,
including a load whose store is unchanged. Erasing a step of a silent
image spends one unit of its remaining budget. The
[combinator congruence][congruence] requires an actual target dispatch
when bind or feedback starts another phase, which permits a fresh
local budget. For the single initial dispatch that let-beta removes,
the rank drops from one to zero.
[Ranked simulation foundation][simulation]

The [raw regression][raw-regression] transports an actual infinite
silent loop with a non-immediate substitution image at each feedback
invocation. It also checks both productive-observation directions for
let-beta with a load loop and a parallel writer. The [raw audit][raw-audit]
checks the transitive axioms of the ranked statements and builds a
[smoke module][import-smoke] that imports both public headers. The smoke module
combines pure substitution with exact body equality through the shared
iterator and composes let-beta with a parallel peer.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterLowerRawSubstitution.lean
```

[transport]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Thms.lean
[regression]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Regression.lean
[audit]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Axioms.lean
[simulation]: https://github.com/hiloopai/silmaril-lean/pull/5865
[raw]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Simulation/Thms.lean
[raw-regression]: ../../../tests/ssa/BrookesLetParIterLowerRawSubstitution.lean
[raw-audit]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Simulation/Axioms.lean
[congruence]: https://github.com/hiloopai/silmaril-lean/pull/5885
[contextual]: https://github.com/hiloopai/silmaril-lean/pull/5917
[import-smoke]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Substitution/Simulation/ImportSmoke.lean
