# Neel Krishnaswami’s SSA calculi

**Neel Krishnaswami** wrote the definitions, proofs and notes in
*ssa-v2* at `80df7eaef18731316a51ccf036a32b6eb662b033`.
Silmaril publishes this adaptation with his permission. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) identifies the source tree.
For Silmaril’s other SSA calculi and the separate port of Ghalayini’s thesis,
see the [compiler guide](ssa.md).

## Imports and names

For `lean/SSA/X/Y.lean` import `Silmaril.SSA.Krishnaswami.X.Y.Thms`.
The declaration namespace is `SSA`. For example, the theorem that changing
the dominance derivation preserves the translated region is available through

```lean
module

public import Silmaril.SSA.Krishnaswami.Ord.DC2.Thms

#check SSA.Ord.Iface.Der.reg_eqv_general
```

The complete import is `Silmaril.SSA.Krishnaswami.Thms`. There are 495 topic
files at the pin. Four lie outside the transitive imports of the original
`lean/SSA.lean`. Silmaril also exports these four modules,
`Conc.TermSim`, `Conc.MetaRewrite`, `Conc.MetaEtaVal` and `Std.MetaRewrite`.

In the tables, insert the module between `Silmaril.SSA.Krishnaswami.` and
`.Thms`. Prefix each declaration with `SSA.`.

## From iteration to ordinary SSA

| Module | Declaration | What it gives |
| --- | --- | --- |
| `Cat.FreydEquiv` | `elgotFreydEquivIndexed` | Equivalence of the two presentations of Elgot Freyd categories over the same value category |
| `Iter.Sound` | `Interp.sound` | Soundness of λ_iter equations on effectful terms |
| `Lab.Sound` | `Interp.sound_lab` | Soundness for both regions and label terms in λ_lab |
| `Trans.Equivalence` | `Eqv.iff_C`, `LEqv.iff_D` | Preservation and reflection of equations by the two translations |
| `Trans.CPS` | `Tm.C_eq_E_dc` | Agreement of the label translation with linear-use CPS in EEC† |
| `EEC.Purity` | `EEC.Interp.sound_cmp_pure` | Soundness with purity as the side condition on uniformity |
| `EEC.DualInvol` | `EEC.CEq.dc_iff_pure` | Preservation and reflection by computation duality with that side condition |
| `Model.KleisliModel` | `KleisliModel.exists_elgotModel` | One EEC† model realizing a given strong Elgot monad on types in both fragments |
| `Complete.Complete` | `Eqv.iff_interp`, `LEqv.iff_interp` | Equality in every small indexed model characterizes derivability |
| `Lex.Back` | `Rgn.back_tr` | Round trip for lexical SSA, with explicit label renaming |
| `Ord.Strict` | `Rgn.strict_eqv` | Conversion to strict form preserves lexical equality |
| `Ord.DC2` | `Ord.Iface.Der.reg_eqv_general` | Two rooted derivations for the same program and retained blocks give equivalent regions, even with unreachable blocks |
| `Ord.Reorder` | `Ord.SRgn.eqv_of_reorder` | Equivalent strict regions given a reordering of their blocks |

Typing is intrinsic. λ_iter has two effects, and pure terms enter its
equational theory by subsumption. The completeness theorems quantify over
objects, arrows and computations in universe zero. Lexical SSA inherits
equality via translation to λ_lab. The ordinary control-flow graph uses the
label context of each block, which may include unused targets.

Proofs §§10–11 (`notes/proofs.md`) give the result numbers. The pin leaves the EEC†
Kleisli construction over bases other than types and the general identification
of the direct fragment with an induced strong monad open. SSA §5 (`notes/ssa.md`) sets
aside the nesting criterion of §3.6. The converse of (E3) is also open. It
asks whether the region equations of Ghalayini and Krishnaswami generate
all of the inherited equality.

## Assertions, machine runs and concurrency

| Module | Declaration | What it gives |
| --- | --- | --- |
| `Nom.Restriction` | `Nom.exists_fresh_perm` | Moves names off a forbidden set while fixing a disjoint set, for finite sets of names |
| `Dom.ContMonad` | `ContMonad.toIndexedElgotFreyd` | Iteration by least fixed points |
| `Tree.DaggerUnique` | `Tree.eq_dagger_of_fix` | Uniqueness for solutions of the loop equation that are bottom wherever the least solution is bottom |
| `Run.Frame` | `Machine.Triple.frame` | Frame rule with finite supports for postcondition and frame |
| `Ghost.Triples` | `triple_new` | Total triple for fresh name generation |
| `Ref.Sound` | `Ref.Der.sound` | Validity of derivations with assertions in the calculus without threads |
| `Par.Local` | `Machine.PExits.seq` | Serializes a two-thread exit with the local thread first, given the invariants and support bounds |
| `Model.RARefine` | `raW_par_mono` | Parallel refinement on well-formed release/acquire stores |
| `Thread.Total` | `Machine.GoodPool.run_total` | No divergence or blocking for good pools under the total, well-founded safety discipline |
| `Seg.Res` | `Machine.toRes` | Elgot monad morphism to the quotient of finitely supported thread trees by bisimulation |
| `Conc.Sound` | `Ref.CDerOn.sound` | Joint soundness of concurrent typing and equations for a chosen set of rules |
| `Std.Example` | `Std.prog1_returns` | A child writes a heap cell. After joining, the parent reads and frees it. Runs cannot fault, diverge or block, and every exit returns 1. |

The assertions guide §5 (`notes/lab-assertions-lean.md`) and concurrency guide (`notes/concurrent/lean.md`)
cross-reference the numbered claims in the notes. Read the following results
with their hypotheses, especially where a status table predates a proof.

- **Model assumptions.** Assertions are families of sets of states.
  Both soundness theorems assume equivariance, valid specifications and
  three conditions on names. `Machine.NoInvent` bounds the support of an
  outcome by that of the action and state. `NomSepAlg.W1` and `NomSepAlg.W2`
  constrain the support of joined states and allow renaming to fresh names in
  one part. `Ref.Der.sound` also assumes valid region axioms.
  `Ref.CDerOn.sound` requires local actions, sound effect generators and
  validation of the laws and effect transfer enabled by the chosen rules.
- **Thread equations.** `Std.CEq.teqAt_std_inner` allows effect transfer
  for equations derived without thread or lock laws.
  `Std.CEq.poolEqAt_std_inner_noEqEffect` gives pool equality when effect
  transfer is disabled. The full `Std.CEq.poolEqAt_std_of_thr` requires
  `Ref.PoolThreadLaws` and, if transfer is enabled, effect preservation by
  pool equality. Of the 15 fields, `Thread.PoolLawGoals` proves
  `newlockDestroy`, `acquireAcquire` and `acquireRelease`. The pin leaves
  the full instance open.
- **Lock precision.** In the pinned model, `LocksPrecise sem p` means
  that the formula of every lock cell in `p` is precise. For example,
  `Machine.TEq.refl` needs this property of the current part and of
  every part satisfying any formula. Release safety alone does not
  supply those hypotheses at this pin.
- **Observations.** `Std.CEq.exits_ctx_std_inner` gives matching exits and
  absence of faults in typed contexts. `Machine.TEq.equivS_of_depth`
  proves full pool equivalence at bounded thread depth. The unbounded
  divergence and infinite-run clauses of (P7) remain open, as do the general
  closed-program effect claims (T5) and completeness with assertions.
- **Determinism.** `Ref.teqAt_det` uses refinement, validity, nonblocking
  on both sides, and determinism and totality on the right.
  `Machine.DetCounter.det_nb_false` exhibits the failure without totality.
- **Rewriting.** `Ref.CDerOn.rewrite_typing` needs equality of values in
  every environment, congruence of thread generators, region subeffecting
  and exclusion of the two effect-transfer rules. `Std.prod_eta` contracts
  a product expansion under `Ref.CRule.NoRoInv`. Typing preservation also
  depends on the direction of a law, as illustrated by
  `Ref.CDerOn.not_inhale_jump_fresh`.

## What Silmaril changed

The pinned development uses Lean and Mathlib 4.34.0. These headers use
Silmaril's [toolchain](../../../lean-toolchain) and [dependency pins](../../../lake-manifest.json).
They expose computational definitions. Short proofs may appear in the
headers. Longer proofs are in `Silmaril/Proofs/SSA/Krishnaswami/`.
Some topics need intermediate headers because later definitions use
earlier theorems. The final `Thms` import re-exports each such stage.
Source file and note references inside comments use Krishnaswami's
original paths.

Six theorem names occurred twice. Both imports for each still provide the
same theorem. The shared statements are as follows.

| Names under `SSA` | Shared header |
| --- | --- |
| `Ren.comp_apply`, `Ren.id_apply`, `Ren.wk_apply` | `Iter.SubstLemmas` |
| `Rgn.ren_id` | `Ord.RegRen` |
| `Machine.Acts.op` | `Par.ActsLoop` |
| `Pool.Cfg.setThr_comm` | `Thread.PoolParts` |

`FMap.insert_comm` also lives in `Thread.PoolParts`.
`setThr_comm` uses the implicit parameter names `t` and `a` from
`PoolClosed4`. In `PoolFrameRun` they were `s` and `t`.

Silmaril updated deprecated conditional simplification lemmas, removed
unused simp arguments and retained instance parameters explicitly where
needed. New internal lemmas factor Krishnaswami's proofs, for example
product extensionality, closure of finite supports under updates and
unions, the powerset monad laws and the state algebra for locks and known
names. In `Std.pt` the singleton is written as an equality predicate.
These changes preserve the public statements and their hypotheses. The
limits above describe the pinned source. Later changes to lock precision
and effect subtyping are outside this API.

## Checking the complete import

Run from the repository root.

```sh
lake --wfail build +Silmaril.SSA.Krishnaswami.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.Krishnaswami.Thms
```

The [audit](../../../tests/ssa/krishnaswami/Audit.lean) checks the 495 public
imports and both local source trees. It follows types and proof bodies
transitively, including private and generated declarations. It accepts
only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay also
checks dependencies. These commands require only this checkout and its
pinned dependencies.

The source has 8,658 distinct public theorem names. Kernel counts also
include generated declarations and the separately checked proof helpers.
Compiler-generated matchers and size lemmas are toolchain dependent.
The checked derivation and soundness proof in `Ref.Sound` are included
directly. Building them does not run the source's `lean/tools/gen_sound.py`.

## Sources cited by the development

Krishnaswami’s calculus notes (`notes/lambda-iter-and-eec.md`) draw on Jad Elkhaleq Ghalayini’s
*Categorical Imperative Programming*, Ghalayini and Krishnaswami’s
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
and Egger, Møgelberg and Simpson’s [linear-use CPS translations](https://arxiv.org/abs/1209.4268v2).
The SSA notes (`notes/ssa.md`) also discuss [Leißa and Griebler’s nesting criterion](https://arxiv.org/abs/2604.09961).

The assertion theory (`notes/lab-assertions-theory.md`) and thread design (`notes/lab-assertions-fork.md`) identify further
sources, including Calcagno, O’Hearn and Yang on [local action](https://doi.org/10.1109/LICS.2007.30),
Goncharov, Rauch, Schröder and Jakob on [resumptions](https://arxiv.org/abs/1405.0854v4),
Matsushita and Tsukada’s [Nola](https://doi.org/10.1145/3729250), and
Kammar, Liell-Cock, Lindley, Matache and Staton on [dynamic threads](https://arxiv.org/abs/2602.05850v1).
