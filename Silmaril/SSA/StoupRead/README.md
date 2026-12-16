# Standard reads and stoup substitution in Neel Krishnaswami's concurrent SSA

**Neel Krishnaswami** designed the calculus and authored *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and the
[scholarly references](../../../docs/projects/ssa-krishnaswami.md#sources-cited-by-the-development).
The counterexample and domain argument are new Silmaril proofs.
The pinned rules, standard specifications and effects are unchanged.

## S4 fails even for the standard model

See `notes/concurrent/{theorems,proofs-syntax}.md` (S4),
`lean/SSA/Conc/{MetaStoup,MetaThen,Rules}.lean` and
`lean/SSA/Std/{Specs,Eff}.lean`. Import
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
equality. They use `Std.specs`, `Std.eff` and no custom equations.
The [earlier result](../../../docs/projects/compilers/ssa-refined-concurrent.md)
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

```sh
lake build --wfail +Silmaril.SSA.StoupRead.Thms
lake env leanchecker --fresh Silmaril.SSA.StoupRead.Thms
```
