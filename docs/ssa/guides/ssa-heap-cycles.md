# Neel Krishnaswami’s threaded S8 on the standard heap

**Full λ_lab equality does not lift to inner threaded equality, even
with two partial typings at the same grade.** Removing one unreachable
block from a scheduler loop witnesses the failure. The result holds
for every infinite name type with decidable equality, with the pinned
`Std.thr`, `specs`, `eff` and `ax`. For the outer thread laws and for
two total typings on this heap the question remains open here.

Neel Krishnaswami wrote *ssa-v2*, the notes, the original calculi and
their proofs. The revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The independence proof below is new Silmaril work. It leaves the
pinned syntax, specifications, model, effects and rules unchanged.

## Which question is answered?

See [S8 under Judgements](../ssa-v2/concurrent.md#judgements),
`notes/lab-assertions.md` §6.1, `notes/lab-assertions-issues.md` issue 2
and `notes/concurrent/theorems.md` §6.1. The notes distinguish pure
uniformity from the problem of typing intermediate rewrites.
[Full lifting without uniformity](ssa-allocating-exits.md) still holds
on this heap. [The loop reduction](ssa-uniform-exits.md) proves that
full λ_lab equality preserves intermediate partial typability and
identifies a remaining equation. This page resolves its **inner**
case, previously open in that guide.

The [public header](../../../Silmaril/SSA/RestrictiveExits/Cycles/Thms.lean)
uses `Silmaril.SSA.RestrictiveExits.Cycles`. It re-exports the
[programs and propositions](../../../Silmaril/SSA/RestrictiveExits/Uniform/Defs.lean)
and the [reduction](../../../Silmaril/SSA/RestrictiveExits/Uniform/Thms.lean).

| Declaration | Result |
| --- | --- |
| `separate` | No inner derivation exists at any inhabited precondition. |
| `equation_iff_empty` | The equation holds exactly when the set of input resources is empty. |
| `not_regionS8` | Refutes inner lifting on real regions by instantiating the witness at `emp`. |
| `not_loopS8` | Refutes the inner pure loop principle by `Uniform.heap_iff`. |
| `padded_no_total` | No total typing of the padded program at any grade on an inhabited input. |
| `cancel_lock_iff` | A typed lock cancellation around the padded program is derivable exactly for the outer flag. |

In `LoopS8` a pure map intertwines two bodies by an unrefined
equation. The compared loop is already a refined solution of the
first loop’s unfolding equation at the **entire calculated input**.
The conclusion equates it with the first fixed point. If this principle
held, `heap_iff.mpr` would lift the region equation below. Thus even
these premises cannot force the comparison for `false`. The direct
witness is a region pair. The loop refutation uses the reduction,
without selecting a ghost sort or weakening the unfolding premise.

## A dead block is enough

Both programs jump to the live block with unit argument. There are
no ordinary exits (`LTy.top`). The second program adds a dead block.

```text
live() = choose(); goto live()
dead() = goto dead()
```

Krishnaswami’s `LEqv.fix_dead` uses pure uniformity with the first
projection. In the direction of execution this sends a unit entry
to the left summand of two unit entries. The live block never jumps
to the right. `Uniform.Scheduler.dead_entry` gives the unrefined
equation and `Scheduler.both` supplies both partial typings with
`Fx.none`. The empty resource belongs to `emp`. An impossible
precondition instead permits the equation by `eqBot` and consequence.

The two loops have the same behavior as real programs. The proof
distinguishes **derivations** using a test on syntax. In particular,
the earlier `Scheduler.no_variant` only excluded a decreasing typing
for a real body. Here every inner equational detour is covered.
Factoring the projection through sum-tagged administrative phases,
even with separate decreasing steps, cannot prove this comparison
using the pinned inner rules.

## How the separation works

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Cycles)
define an auxiliary test in `SSA.HeapTest`. The test records finite
outcomes with a bit for a scheduler event, and a separate proposition
called a mark. The mark is never a jump. A scheduler choice takes
the left branch in the test. A thread or lock operation produces a
mark and no finite outcome. These conventions are proof devices and
make no assertion about scheduling or the semantics of divergence.

* A loop passes on any mark reached after finitely many rounds.
  It also generates a mark if the recursive entry carrier is a
  subsingleton and feedback can keep traversing finite paths that
  each contain a scheduler event. At the live entry this condition
  holds after every round. The padded carrier is `Unit ⊕ Unit` and
  neither component itself produces a mark. The test distinguishes
  the two programs on every heap.
* The carrier test ignores the ordinary exits, so changing an exit
  adapter preserves it. Diagonal flattens two layers of feedback on
  the same carrier. Grouping paths at outer jumps preserves recurrence
  whether there are finitely or infinitely many outer jumps.
  Well-founded induction validates the existing uniqueness rule
  whenever a derivation invokes it. The separating example needs no
  variant.
* An auxiliary world is an infinite set of known names with infinite
  complement. Finite outcomes grow that set by an infinite interval.
  An interval can be split around two disjoint finite sets of bound
  names in either order. Even a pure jump allows this growth. Thus
  administrative composition and discarding a fresh name can preserve
  the **exact** final world. Nominal permutations fit existential
  witnesses inside a world and fresh ghost witnesses inside an
  interval. Heap updates replay beside disjoint frames.
* The induction `rules` quantifies over all frames, including tokens
  and obligations. Every tested outcome satisfies its exit. Total
  typing requires an outcome or a mark. A read-only grade yields no
  mark and at most one value, with the heap unchanged, uniformly
  on larger worlds. These properties suffice for discard, duplicate,
  commutation, the read-only invariant and equality-based effect
  transfer. For havoc absorption the original safety theorem supplies
  the initial footprint even if the test never returns.

The [singleton-model separation](ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general)
inspired the carrier test and the joint induction. Here the heap
contains ordinary cells and pointers, allocation introduces genuine
fresh names, and all twelve heap axiom schemas are checked.

## Exact limits

Inner (`false`) proofs can use thread typings and congruences.
Outer (`true`) proofs additionally admit laws of threads. On any
inhabited input of the form `R.assn ∗ F`, wrap the padded program in
creation and immediate destruction of a fresh lock for `R`. This
produces a mark in the test. Both sides are typable and the pinned
outer `newlockDestroy` law cancels the wrapper. The client below
instantiates this with the empty invariant. Thus this test **fails
on a derivable outer equation**. An invariant for the outer question
would have to account for matching lock operations and for running
a forked child through a join. The lock result does not decide outer
equality of the two original loops.

With no ordinary exit, the unmarked padded term has neither kind
of evidence required by the test for totality. This proves
`padded_no_total`. The [two-total-typing refutation for arbitrary
valid specifications](ssa-total-exits.md) changes the specifications
and does not resolve the same question for the pinned standard ones.

## Source correspondence

| New proof modules | Corresponding material under `lean/SSA/` |
| --- | --- |
| `Paths`, `Group`, `Iteration`, `Feedback`, `Fix`, `Structural` | `Lab/{Eqv,Fix}`, `Conc/Rules`, `Ref/RulesTotal` |
| `World`, `Kernel`, `Names`, `Supply`, `Framing` | `Ref/Assn`, `Conc/{Model,Step}`, `Ghost/{Fam,Triples}` |
| `Evaluation`, `Behavior`, `Loop`, `Read`, `Holds`, `Prefix`, `Action`, `Ghost` | `Conc/{Embed,Rules}`, `Std/{Sig,Specs,Eff}` |
| `Pairs`, `Cancel`, `Exchange`, `Cells`, `HeapLaws`, `Laws`, `Rules`, `Separate` | `Std/{AxAgree,HeapAlongSteps,MetaAx}`, `Conc/{LawAgree,Rules}` |

## Reproduce

Save this [public import client](../../../Silmaril/SSA/RestrictiveExits/Cycles/Examples.lean)
as `HeapCycleClient.lean`.

```lean
module

import Silmaril.SSA.RestrictiveExits.Cycles.Thms

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
open Uniform

noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev r := Scheduler.one.emb T
private abbrev s := Scheduler.two.emb T

example : LEqv Scheduler.one Scheduler.two ∧
    D (.reg .part .top r .emp Fx.none) ∧ D (.reg .part .top s .emp Fx.none) ∧
    ¬ D (.eqReg false .top r s .emp) := by
  obtain ⟨d, e⟩ := Scheduler.both (𝔸 := ℕ) .emp
  exact ⟨Scheduler.dead_entry, d, e, Cycles.separate (P := .emp) ⟨_, rfl⟩⟩

example : ¬ LoopS8 (specs ℕ) (eff ℕ) (ax ℕ) false :=
  Cycles.not_loopS8

private abbrev R : FmlIn T [] := BodyIn.emp.fml 0

example (b : Bool) :
    D (.eqReg b .top (.newlock R (.destroy (.var .z) s.wk)) s (R.assn.star .emp)) ↔ b = true := by
  apply Cycles.cancel_lock_iff
  rw [SSA.Std.star_emp, show R.assn = Assn.emp from fml_emp_assn 0]
  exact ⟨_, rfl⟩
```

```sh
t=Silmaril.SSA.RestrictiveExits.Cycles.Examples
lake build --wfail +$t
lake env lean -DwarningAsError=true -DautoImplicit=false HeapCycleClient.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
```

For an individual theorem append
`#print axioms Silmaril.SSA.RestrictiveExits.Cycles.not_loopS8`
to the client.
