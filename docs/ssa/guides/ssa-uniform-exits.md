# Neel Krishnaswami’s threaded S8 and pure loop uniformity

**Standard heap code already has full lifting without pure uniformity.**
See the [S8 ledger under Judgements](../ssa-v2/concurrent.md#judgements)
and [the allocating heap theorem](ssa-allocating-exits.md).
For full λ_lab equality, the new result settles **intermediate partial
typability** and reduces the equation question to **one loop comparison**.
It proves the comparison for measured loops with a basic commuting
square, including dead-block elimination after a thread join.
The unmeasured comparison on the standard heap remains open.

Neel Krishnaswami wrote *ssa-v2*, its notes, the Lean calculi and
the original proofs. The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The reduction, measured rewrite and obstruction below are new Silmaril
results. All use the original rules. The source question is (S8) in
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-issues.md`
issue 2. In `notes/concurrent/theorems.md` §6.1, Krishnaswami separates
uniformity from the difficulty of typing intermediate terms.

## Index by question

The [definitions](../../../Silmaril/SSA/RestrictiveExits/Uniform/Defs.lean)
and [theorem header](../../../Silmaril/SSA/RestrictiveExits/Uniform/Thms.lean)
use the namespace `Silmaril.SSA.RestrictiveExits.Uniform`. Both
`false` (inner) and `true` (thread laws allowed) are covered.
The flag controls equations. Even inner equations can use thread
congruences.

| Question | Result |
| --- | --- |
| Can intermediate unrefined terms lose partial typability at restrictive exits? | `heap_reg` constructs a partial typing at some grade from full `LEqv` and one typing in either mode. `heap_lab` preserves all entry assertions with the promises reset to `Fx.none`. |
| What is left to prove for the equation? | `heap_iff` gives a necessary and sufficient loop condition for two-sided region S8. `heap_common_grade` gives the same equivalence when both grades are `Fx.none`. |
| When can the pinned rules already perform uniformity? | `heap_measured` derives the equation and types the compared label with all original promises. `heap_dead` needs no proof about the extra component. |
| Can the rewrite be used in a threaded program? | `heap_context` lifts any basic equation inside a typed context. `Stages.joined` is a concrete measured loop rewrite under join. |
| Can the decreasing measure always be supplied? | `Scheduler.no_variant` excludes it on every inhabited domain for a scheduler cycle, even after an arbitrary λ_lab rewrite of the body. |

The [general two-total-typing counterexample](ssa-total-exits.md)
answers the ledger’s conjecture for **arbitrary valid specifications**.
The [inner uniformity counterexample](ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general)
uses a singleton state and location carrier and no region axioms. Neither
excludes derivations using the standard heap, its ghost operations and
`Std.ax`. The [sequential theorem](ssa-sequential-exits.md) can use
`Ref.Der.fixSim`. No such rule occurs in the pinned `Ref.CDer`.

## Exact reduction

`RegionS8` asks for an equation between two embedded real regions
given full `LEqv` and two partial typings at the same input and exits.
On the heap any two grades can be weakened to the common grade
`Fx.none`. Total typings can be forgotten. The equivalence concerns
the partial question. It does not equate partial and total typability.

In `LoopS8` the ordinary exit is the current label. Write `;` for
running the label on the left and then the label on the right.
Let `t` and `u` be loop bodies and `h` a pure comparison between
their recursive entries. The unrefined commuting square is

```text
t ; (id + h) = h ; u
```

Here `+` routes a jump to either the ordinary exit or the recursive
entry. Take the full input calculated by `wp` for `fix id t` at a
given ghost sort and exit. At that input, suppose the compared
program `c = h ; fix id u` already solves the **refined** equation
`c = t ; [id, c]`. The remaining question is whether it equals
`fix id t` there. This is uniqueness only for that particular
comparison. It asks for no arbitrary fixed point uniqueness rule.

* `wp_equal` and `admits_iff` preserve the calculated domain for
  **every** specification and the same ghost sort. A pure comparison
  acts by inverse image. Its direct image carries a postfixed point
  of one loop to a postfixed point of the other. This adapts the
  sequential proof to threaded resources.
* `lift_of_loop` uses induction over full `LEqv`. At each uniformity
  step the induction hypothesis for the square supplies the refined
  unfolding equation above. Bind the exit adapter outside the loop,
  then use stoup β. Factor actions through a bound label as well.
  This avoids any assumption that the region axioms are closed under
  substitution. Transitivity and congruences use the calculated inputs.
* `loop_of_region` proves necessity. Expand labels at products and
  arrows by η, and apply the region property to jumps with a fresh
  variable. Admission constructs both partial typings.
* On the heap, `Allocating.heap_admits` extracts admission from a
  full typing. This gives `heap_iff` with exactly `Std.thr`,
  `specs`, `eff` and `ax` on any infinite name type with decidable
  equality. The calculation tolerates allocation and restrictive,
  value-dependent exits. It does not discard thread resources.

## How to use the positive fragments

For a basic rewrite in a typed one-hole context, `heap_context`
accepts all side rules and a single hole typing of either mode.
For other specifications, `realized_context` uses the pinned soundness
hypotheses, substitution closure of laws, and
[`Realizes`](../../../Silmaril/SSA/RestrictiveExits/Realizes.lean) for
the hole’s original actions. Every framed post admitted by such a
specification must be an actual step with no bound names. This condition is
additional to validity and distinct from precision of lock formulas.
The standard allocation action fails this test. Use `heap_context`
for it. `in_context` also accepts admission directly.

For a pure uniformity step, give `heap_measured` a `BasicEq` proof of
the square, a partial typing of the exit adapter and a partial typing
of the first body whose recursive calls lower an equivariant,
well-founded variant. The input is the existential closure of that
indexed refinement. The proof constructs the first loop typing,
transfers admission to the comparison, lifts the square and applies
`CDer.fixUnique`. It uses the inner equation to restore the compared
label’s grade promises. Neither the second body nor any intermediate
term needs a supplied typing. For general specifications, `measured`
uses admission of the comparison and does not require purity.

## The limit of the measure proof

`Scheduler.one` repeatedly chooses left or right and calls the same
entry in either case. `two` adds an unused recursive entry.
`dead_entry` instantiates Krishnaswami’s `LEqv.fix_dead`.
`both` constructs both partial typings at every input, even
exactly the empty resource. One round always permits a recursive
jump on the identical resource. A decreasing typing would therefore
supply a smaller variant at that same resource. Well-founded
induction excludes every member of the purported domain.

This excludes the direct variant argument even for an equivalent
real body. It does **not** refute the equation on the standard heap.
A separation proof would have to cover all equational detours,
including the standard heap axioms and, for the outer flag, thread
laws. The positive theorem gives no termination guarantee for a
rewritten program and does not compare arbitrary concurrent programs
by λ_lab equality.

## Reproduce the join rewrite

The second live block jumps to the first, which exits. The measure
decreases from right to left in a binary sum. An unreachable third
block calls itself. Both versions retain the resource transferred by
join and any frame. This [checked example](../../../Silmaril/SSA/RestrictiveExits/Uniform/Examples.lean)
witnesses the handle for every environment and a returned heap with
the cell `0 ↦ ptr(1)`. Save it as `UniformClient.lean`.

```lean
module

import Silmaril.SSA.RestrictiveExits.Uniform.Thms
import Silmaril.SSA.RestrictiveExits.TemporaryClient

open SSA SSA.Ref SSA.Std SSA.SepAlg
open scoped ProdAlg
open Silmaril.SSA.RestrictiveExits
open Uniform.Stages

noncomputable section

private abbrev Γ : Ctx sig := .base .tid :: Temporary.ctx
private abbrev Q : FmlIn (thr ℕ) Γ := Temporary.formula.wk
private abbrev v : Tm sig .pure Γ (.base .tid) := .var .z

example (γ : (model ℕ).env Γ) : ∃ w, w ∈ ((handle v Q).star .emp).sat γ := by
  rw [SSA.Std.star_emp]
  exact ⟨(_, .none), rfl, rfl⟩

example (a : ℕ) : ∃ w ∈ (Q.assn.star .emp).sat ((((), 1), 0), a), w.1.1 = Temporary.pointer := by
  rw [SSA.Std.star_emp]
  exact Temporary.witness 0 1

example (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b (.arr .unit (Q.assn.star .emp).wk .one)
      (.join v (short.emb (thr ℕ))) (.join v (padded.emb (thr ℕ))) ((handle v Q).star .emp)) :=
  joined v Q .emp .one
```

```sh
t=Silmaril.SSA.RestrictiveExits.Uniform.Examples
lake build --wfail +$t
lake env lean -DwarningAsError=true -DautoImplicit=false UniformClient.lean
make check CHECK_TARGETS="+$t"
lake env leanchecker --fresh "$t"
```

## Source correspondence

| [New proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Uniform) | Pinned modules under `lean/SSA/` |
| --- | --- |
| `Domain`, `Compose`, `Reduction` | `Lab/{Eqv,Derived,SubstLemmas}`, `Conc/{Embed,Rules}` |
| `Measured`, `Stages` | `Lab/Fix`, `Ref/RulesTotal`, `Conc/{Rules,MetaStar,Model}` |
| `Scheduler` | `Std/{Sig,Specs,Eff}`, `Ref/{Assn,RulesTotal}` |
| Context corollaries | `Conc/CtxTy`, `Std/MetaAx` |
