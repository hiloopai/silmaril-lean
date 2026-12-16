# Standard reads and stoup substitution in Neel Krishnaswami's concurrent SSA

**Neel Krishnaswami** designed the calculus and authored *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and the
[scholarly references](../../../docs/ssa/guides/ssa-krishnaswami.md#sources-cited-by-the-development).
The counterexample, domain argument and read-path theorems are new Silmaril proofs.
The pinned rules, standard specifications and effects are unchanged.

## S4 fails even for the standard model

See `notes/concurrent/{theorems,proofs-syntax}.md` (S4),
`lean/SSA/Conc/{MetaStoup,MetaThen,Rules}.lean` and
`lean/SSA/Std/{Specs,Eff,MetaAx}.lean`. Import
[Thms](Thms.lean) and open `Silmaril.SSA.StoupRead`.

* `standard_fails` gives two total typings, in the same context, of
  a region and its replacement label. Substitution has **no typing**
  at the given precondition and outer stoup in either mode or at any
  effect. No region equation at either flag can have this left side.
* `label_standard_fails` gives the analogous result under abstraction,
  even allowing a different exit effect. Forgetting totality and taking
  reflexivity of each input supplies the four partial typings and the
  two equations in the equational version of S4.
* `necessary` proves the domain test `Admits` on every derivation,
  including both sides of equations. It allows any effect algebra
  and signature axioms for the standard thread model and specs.
  `admits_ren` and `admits_wk` justify the existential binder cases.

The examples work over any infinite type of names with decidable
equality. The two failure theorems above use `Std.specs`, `Std.eff`
and the empty set of signature equations. `standard_fails_with` proves
`RegionFailure Ax` for **any** signature equations. For the abstraction,
`label_standard_fails_with` proves `LabelFailure Ax` assuming
`CAx.SubstClosed Ax`. [`Standard.failures`](Standard/Thms.lean)
instantiates both conclusions with the actual heap equations `Std.ax`
using Krishnaswami's `Std.ax_substClosed`.
The [earlier result](../../../docs/ssa/guides/ssa-refined-concurrent.md)
used a weakened read postcondition. We reuse its `owned` and `readJump`
definitions and adapt its simultaneous induction and abstraction argument.

## What goes wrong

Start with one cell at the location in the environment, containing zero.
Read that location, observe unit on `someZero`, and jump with unit.
The read returns the exact cell and value. The observation asks for
a zero cell at **any** location. It is functional because the observed
value is unit. The rule `roInv` recovers the original cell at the exit.
The replacement label reads the named cell and jumps to the outer exit.

After substitution the observation's continuation contains the second
read. The observation rule checks this continuation for every heap
in the selected observation fiber compatible with its frame. On
the initial singleton its residual heap must be empty. Thus every
singleton location would have to contain the address of the next
read. Two distinct names contradict that requirement.

[Domain](../../Proofs/SSA/StoupRead/Domain.lean) checks this reasoning
through the structural rules, including existential witnesses, arbitrary
frames, effect transfer and ghost assertion equality.
[Obstruction](../../Proofs/SSA/StoupRead/Obstruction.lean) supplies the
typings and the inhabited singleton. The obstruction uses an imprecise
observation. It is a failure of syntactic derivability. The heap machine
does not move the value or lose the cell. The pinned restricted theorem
and Silmaril's semantic substitution theorem remain applicable in their
respective domains.

## S4 holds for paths of reads

Use [Path/Thms](Path/Thms.lean) with the standard specifications.
[`Path r n`](Path/Defs.lean) describes exactly `n` reads followed by
a direct jump to an arrow stoup. Zero reads are allowed. The locations
and the jump argument can use earlier results, and locations can alias.
For a label body, the path is under one lambda. The **replacement**
label can have arbitrary syntax and use all the typing rules.

* `reaches`, `reaches_eq_reg` and `reaches_eq_lam` extract `Reaches`
  from unrestricted derivations, for any effect algebra and equations.
  On a path, every admitted part contains each required singleton.
  Passing the actual value to each continuation leads to an exit that
  accepts the **same** part. The test `Follows` stops at constructors
  outside its grammar, so the converse requires a path witness.
* `rebuild` uses these facts and `Std.eff` to type the path without
  `roInv`. `eliminate` and `eliminate_lam` start with an unrestricted
  typing. The requested output effect `ε` must satisfy `φ.le ε`, where
  `φ` is the exit effect. One can always choose `ε = φ`. Either output
  mode is available regardless of the input mode.
* `subst_region` and `subst_label` give syntactic substitution
  `CTm.ssubst` at that bound and the replacement's mode. To preserve
  the body's original effect, use it as `ε` and prove the bound.
* `subst_eq_region` and `subst_eq_label` take two paths, the equation
  between them, two partial replacement typings and the replacement
  equation at the same flag. They recover both body typings from the
  equation and need **no** bound on effects. The two paths can have
  different lengths.

All four substitution theorems take `CLaw.SubstClosed (Std.eff 𝔸) Ax`.
Use `CLaw.substClosed Std.ax_substClosed` for the heap equations, as
in [`Standard.twice`](Standard/Thms.lean). This instance of `read_twice`
substitutes a second read of the same location, preserving ownership
of the single zero cell at the exit with total mode and effect `Fx.one`.

[Trace](../../Proofs/SSA/StoupRead/Path/Trace.lean) proves the necessary
conditions by simultaneous induction. [Rebuild](../../Proofs/SSA/StoupRead/Path/Rebuild.lean)
introduces an existential ghost for each cell's value and frames the
possible remainders of the entry assertion. The standard read returns
the exact singleton and value. Uniqueness of the value and of the join
recovers the original part for the next step. Krishnaswami's
`CDerOn.ssubst_*_of_noRoInv` then applies. For label equations,
`effLab` restores the original annotation after substitution.

This reconstruction does not cover observations, branching, loops or
other actions in the body. The counterexample rules out extending it
to arbitrary observations. The results concern the pinned syntactic
judgments and leave semantic substitution unchanged.

## Check both results

```sh
lake build --wfail +Silmaril.SSA.StoupRead.Standard.Thms
lake env leanchecker --fresh Silmaril.SSA.StoupRead.Standard.Thms
```
