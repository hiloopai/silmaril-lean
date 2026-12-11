# Exact renaming of canonical SC LetParIter machines

Import [`Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms`][transport].
Given exact typing evidence `d`, a type-preserving renaming `r`, a free
environment `γ`, and a target bound environment `ρ`, the theorem
`Divergence.lower_rename d r γ ρ` proves

```lean
lower (LetParIter.Typing.rename r d) γ ρ =
  lower d γ (LetParIter.pullBound r ρ)
```

`pullBound` uses the existing typed denotation's environment pullback. Its
lookup law reads slot `r.toFun i` and casts the value along `r.typed i`.
Its binder law sends `(ρ, a)` along `r.up A` to `(pullBound r ρ, a)`.
The renaming may permute, duplicate, or discard target slots, subject to
the type constraint.

The result is equality of `Lowered` values. Rewriting this equality
transports the control type, entry, and machine together, including
dependent continuation and feedback controls. Each step, raw label and
return is preserved for every store. The theorem covers every constructor
of exact typing evidence, including iteration and parallel.

The three insertion lemmas use the following environment shapes.

| Theorem | Target environment | Original environment |
| --- | --- | --- |
| `lower_lift` | `(ρ, x)` | `ρ` |
| `lower_underBinder` | `((ρ, x), y)` | `(ρ, y)` |
| `lower_underTwoBinders` | `(((ρ, x), y), z)` | `((ρ, y), z)` |

The [regression][regression] exercises contraction, a lifted parallel
store and load loop, and insertion below one and two binders. The
[audit][audit] checks the theorem and environment API dependencies
and the four regression theorems transitively. Its import of the regression
makes both part of the same Lake target for scoped and full CI.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Axioms'
```

[transport]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Thms.lean
[regression]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Regression.lean
[audit]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Transport/Axioms.lean
