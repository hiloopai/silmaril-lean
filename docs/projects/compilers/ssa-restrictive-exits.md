# Neel Krishnaswami’s λ_lab equations at restrictive exits

Neel Krishnaswami wrote *ssa-v2*, including λ_lab, its threaded refinement
calculus and the one-step lifting proofs. This extension uses revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notices and third-party attribution](../../../NOTICES/KrishnaswamiSSA)
and [pinned development](../../../Silmaril/SSA/Krishnaswami).
The precondition construction, lifting proofs and counterexample here are new.
They leave the pinned rules and the [coverage ledger](ssa-v2/concurrent.md)
unchanged.

## Result for S8

**Two endpoint typings alone do not suffice in the pinned threaded calculus,
even without uniformity.** See the [counterexample](#counterexample-to-two-sided-lifting).
**On the standard heap, one full typing suffices if that endpoint
avoids allocation**, even with both equality-based effects and the
read-only invariant rule. See [S8 for standard heap code](#s8-for-standard-heap-code).

One endpoint suffices in the cases below, even when the input and different
exits require different resources. The conclusion is a derivation in
`SSA.Ref.CDer`, for either value of the thread-law flag. Exits can depend on
the environment and the returned value, and may promise arbitrary effects.
The equation can pass through terms with actions absent from both endpoints.

The question comes from `notes/lab-assertions.md` §6.1,
`notes/lab-assertions-issues.md` issue 2 and
`notes/concurrent/theorems.md` §6.1. The input equation is
[`SSA.ConcurrentSyntax.BasicEq`](ssa-concurrent-syntax.md). This uses
**every** pinned `LEqv` rule except pure uniformity, including transitivity,
both substitution mechanisms via the λ_lab axioms, and loop unfolding,
naturality and diagonal. The [uniformity separation](ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general)
is a different obstruction.

Import [`Silmaril.SSA.RestrictiveExits.Thms`](../../../Silmaril/SSA/RestrictiveExits/Thms.lean).
The declarations are in `Silmaril.SSA.RestrictiveExits`.
`TypedOn` uses the pin’s rule-indexed `CDerOn` in either mode.
`SSA.Conservativity.Typed` uses the full `CDer` in partial mode.
Both existentially quantify the region effect and retain the specified
label refinement. The target `SSA.Conservativity.equation` uses the real
embedding `LTm.emb` at the original refinements.

| Theorem | Evidence needed for the first endpoint |
| --- | --- |
| `lift_without_inv` | A typing omitting just `roInv`. Both effect transfer rules are allowed. No condition on specifications. |
| `lift_graded` | A typing omitting `eqEffectReg` and `eqEffectLab`. Each symbol in the endpoint satisfies `RespectsRO`. |
| `lift_std` | A typing with `CRule.NoEqEffect` on the standard heap. `std_ro` checks the specifications and grades for all five symbols. |
| `lift_unchanged` | Full typing. Each symbol in the endpoint satisfies `Unchanged`. Includes arbitrary loops without actions or using just standard reads and scheduler choices. |
| `lift_pure` | Full typing and Krishnaswami’s `LTm.Pure` for that endpoint. |
| `lift` | `Admits` for some ghost sort. No typing premise. |

`Unchanged` requires every post-state to equal every pre-state for the same
argument and ghost, across all results. `RespectsRO` requires this only for
symbols with some invocation graded read-only. The symbol test uses
`ConcurrentSyntax.Within`. No theorem above needs `FreePre`, a common frame,
closure of the caller’s region axioms under substitution or typing of any
intermediate term. Swap endpoints using symmetry if the other side is easier
to type. The resulting equation may use the full rule set.

## S8 for standard heap code

Import [`Silmaril.SSA.RestrictiveExits.Precise`](../../../Silmaril/SSA/RestrictiveExits/Precise.lean).
`heap_two_sided` answers S8 without uniformity for two full partial typings
at the same refinements if **either** endpoint contains no `alloc`.
`lift_heap` only needs the typing of that endpoint. There is no restriction
on loops, the input or exit assertions, effects, frames, thread tokens,
obligations or the other endpoint. The result uses Krishnaswami's
`Std.thr`, `Std.specs`, `Std.eff` and `Std.ax`. Both values of the
thread-law flag are supported. The path may pass through allocating code.

| Entry point | Result |
| --- | --- |
| `heap_on`, `heap_admits` | Admission from a rule-indexed typing in either mode, or from a full partial typing. |
| `heap_reg_iff` | For a region passing `NoAlloc`, full partial typability is equivalent to admission for some ghost sort. |
| `rewrite_heap`, `rewrite_heap_lab` | The equation and a partial typing of the second endpoint with the first endpoint's exact grade or label promises. |
| `inline_after` | Inline a continuation block under an instruction, with the same region grade. Requires just the original full partial typing and `NoAlloc`. |
| `realized_on`, `lift_realized` | Generic admission and lifting using the semantic hypotheses below. |

### What precision is sufficient?

Specification validity covers the machine outcomes by the specified
postcondition. [`Realizes`](../../../Silmaril/SSA/RestrictiveExits/Realizes.lean)
checks the converse locally. Fix an action argument, a ghost, a pre-state
and a frame. For each permitted result and post-state compatible with
the same frame, the machine on the framed pre-state must have that
framed outcome with **no bound names**. Several outcomes and
state-changing actions are allowed. The criterion concerns all symbols
in the inspected term. It does not mean uniqueness of a footprint or
just precision of read results.

The other hypotheses are those of the pin's inner soundness proof
at tree equality. They are equivariance, no invention of names, W1 and
W2, local actions, precision of the lock predicates, valid
specifications and validity of the chosen region axioms at tree equality
on valid endpoints. The generic result allows any threaded effect
algebra. These are model conditions. There is no premise about lifting
an unrefined equation or about deriving a typing without effect transfer.

### Why this covers equality-based effects

* `HeapSteps` checks `heap_realizes` using the rules in
  `lean/SSA/Std/{Model,Specs}.lean`. For each read, write or free, the
  precondition supplies a cell. Disjointness isolates it from the
  frame. For a scheduler choice both tagged results exist.
* `Returns` uses `lean/SSA/Thread/Ends.lean` and
  `lean/SSA/Conc/{Term,Mach}.lean`. Given an existing backwards
  precondition, it pulls a property of concrete returns into the exit
  family. Each compatible abstract post-state gives a real step.
  The tokens and obligation component stay fixed. Quantifying over a
  remaining tree continuation handles stoup substitution. Intersecting
  a loop invariant with the return property of the remaining loop
  gives a postfixed point, including for partial loops.
* `Precise` uses `CDer.valid` and `EffAt.ro_ends` from
  `lean/SSA/Conc/{Sound,EffRo}.lean`. At each application of `roInv`,
  the semantic read-only property forces returning heaps to equal the
  entry heap. The invariant can therefore be added to the calculated
  exits. Elsewhere the induction in `Endpoint` can ignore grades.
  In particular the two equality-based effect rules need no inversion.
  The standard instance uses `Std.teqAt_ax` and the pinned inner
  effect-preservation results in `lean/SSA/{Std,Conc}/EqTEqEff.lean`.

### Checked store optimization

[`Cell.formula`](../../../Silmaril/SSA/RestrictiveExits/Store.lean) names a
cell at the location supplied by the environment. `formula_cell`
identifies its meaning with the cell assertion and `formula_live` gives
a witness in **every** environment. The store writes the value already
in that cell. The proof uses `Std.ax.writeSame` from
`lean/SSA/Std/AxAgree.lean` and `eqEffectReg` to obtain a read-only
grade at a wider exit. Then `roInv` retains the cell at the original
exit. `needs_transfer` proves that **any** typing at this grade must
include `eqEffectReg`. It makes no necessity claim about `roInv`.

[`inline_store`](../../../Silmaril/SSA/RestrictiveExits/StoreClient.lean)
inlines the local block. `simplify_store` also folds a projection.
The calculation rewrites the continuation, leaving the store in place.

```lean
module
import Silmaril.SSA.RestrictiveExits.StoreClient

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open Silmaril.SSA.RestrictiveExits.Cell
open scoped ProdAlg

example (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg b keep (store.emb (thr ℕ)) (simplified.emb (thr ℕ)) formula.assn) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.reg .part keep (simplified.emb (thr ℕ)) formula.assn Fx.one) := by
  rw [formula_cell]
  exact rewrite_heap fold_block no_alloc store_typed
```

### Remaining standard case

`heap_realizes` proves the local criterion holds **exactly** for the
four nonallocating symbols. By `Std.alloc_mem`, every allocation outcome
binds the returned name. The backwards test of freshness excludes the
support of a value of a fixed ghost sort. The operational step must
also avoid the finite set of known names, which can grow around a loop,
and the support of the framed heap. Compatibility with a new cell
only excludes allocated addresses. A name may still occur as a stored
value. The proof provides no uniform exclusion for all those names.

This is a limit of the criterion. No failure of S8 with standard
allocation is proved. For the two-sided question, the remaining case
here has allocation in both endpoints and no typing or admission
covered by the earlier sufficient conditions. In particular, `lift_std`
still handles allocation if either typing omits equality-based effects.
Neither the rewrites nor the admission equivalence assert preservation
of totality.

## How to obtain and use the precondition

[Definitions](../../../Silmaril/SSA/RestrictiveExits/Defs.lean) and
[contracts](../../../Silmaril/SSA/RestrictiveExits/Contracts.lean) define
`wp Sg B (u.emb T) γ Q`. It maps an exit family to an input family.
`Admits` is pointwise inclusion of the requested input in this family with
the requested exits. A jump selects just its actual exit. An action splits
off a pre-state and retains a residual frame. Every compatible post-state
must feed the continuation. For a fresh result we may exclude the support
of an existential value of sort `B`. A partial loop takes the greatest
fixed point of the monotone backwards map. There is no termination test.
Extra constructors of `CTm` have a permissive fallback used in induction.
The sufficiency and equality theorems apply to real λ_lab code only.

* `wp_equal` proves equality of the calculated families for every environment
  and every exit family. `admits_iff` specializes this to refinements.
* `without_inv`, `graded` and `unchanged` produce a ghost sort and admission
  from the respective typings. `reg_iff` characterizes full region typing
  exactly for state-preserving symbols.
* `type_reg` and `type_lab` derive partial typings. The former gives some
  effect, the latter clears the entry effect promises. Given the first
  partial typing and admission, `same_reg` and `same_lab` recover the
  **original** effect or label promises for the second term by inner equality.

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits)
use the following parts of the pin.

| Construction | Source correspondence |
| --- | --- |
| `Transform`, `Semantic` | `lean/SSA/Lab/{Syntax,SubstLemmas,Fix}.lean` and `lean/SSA/Conc/Embed.lean`. Substitution composes the maps. Nested greatest fixed points satisfy diagonal. |
| `Equivariant`, `Represent`, `Structural` | `lean/SSA/Ref/Assn.lean` and `lean/SSA/Nom/Support.lean`. Permutation transport represents the sets by actual assertions. Products encode environments and sums combine finitely many support bounds. |
| `Action`, `Typing`, `Equation` | `lean/SSA/Conc/{Rules,MetaLaw,Embed}.lean`. A temporary product binder supplies the ghost and exclusions. Existential rules hide it. The proof first uses empty region axioms, then extends to arbitrary axioms. Closed effect bounds and value contexts follow the public Conservativity development. |
| `Guard`, `Endpoint`, `Lift`, `Standard` | `lean/SSA/Conc/{MetaRules,EffAlg}.lean`, `lean/SSA/Ref/RulesTotal.lean` and `lean/SSA/Std/{Specs,Eff}.lean`. A stronger postcondition tracks preservation of the initial state and the exit grade when needed. A decreasing variant supplies a partial loop invariant by existential closure. |

## Checked examples and limits

Import [`Clients`](../../../Silmaril/SSA/RestrictiveExits/Clients.lean).
The `Cell` namespace specializes to the standard machine on natural-number
names. `live` supplies a cell containing zero in every environment.

* `dispose_typed` types a free followed by a jump that requires the empty
  resource. `calculation` composes stoup and product β under the free.
  `dispose_eq` applies `lift_std`. `disposal` checks admission directly.
  `no_frame` excludes **every** common frame of `Conway.framed_reg`.
* `loose` changes just the read postcondition to admit all heaps.
  `loose_valid` checks every triple against the original machine.
  `peek_typed` uses `roInv` to preserve the cell at the exit.
  `peek_not_admitted` excludes **every** ghost sort. The specification permits
  returning the empty heap, so the residual frame would have to own the
  cell already consumed by the precondition. Heap disjointness forbids it.
  `peek_requires_inv` proves that any rule set deriving this typing must
  include `roInv`. `peek_beta` still derives a stoup β equation at that type.

Thus valid specifications and full endpoint typing do **not** imply
admission in general. This counterexample concerns the precondition method.
A different pair gives the negative result below.

## Counterexample to two-sided lifting

Import [`Silmaril.SSA.RestrictiveExits.Counterexample`](../../../Silmaril/SSA/RestrictiveExits/Counterexample.lean).
The names below are in `Silmaril.SSA.RestrictiveExits.Witness`.
`not_lifting b` negates the universal implication even for closed real
regions with one unit exit at a fixed input assertion. It holds for **both**
values of the flag in the pinned threaded calculus.

| Fact | Theorems |
| --- | --- |
| The input has a witness, the machine obeys equivariance, no-invention, action locality, W1 and W2, and both framed specifications are valid. The lock predicates are precise. | `inhabited`, `machine`, `valid`, `read_only`, `read_det`, `locks_precise` |
| The two regions are equal without uniformity, equal in the pin's `LEqv`, and have identical threaded denotations. | `calculation`, `unrefined`, `same_tree` |
| At the restrictive exit, both have full partial typings with the **same** unit effect. Both typings already exist without equality-based effects. | `both`, `both_on` |
| Neither passes the admission test at any ghost sort. Every rule set typing either one must include `roInv`. | `neither_admitted`, `requires_inv` |
| Widening just the exit assertion makes the refined equation derivable. | `wide_eq` |
| At the restrictive exit, the inner equation fails for **every** thread model over this machine. Both flags fail in the particular `outer` model. These exclusions quantify over every effect algebra and use empty region axioms. | `separate_inner`, `separate` |
| The same exclusions hold with the [determinism rule](ssa-deterministic-rule.md) enabled at every premise. | `separate_inner_det`, `separate_det` |

### What changes at the exit

The [witness](../../../Silmaril/SSA/RestrictiveExits/Witness.lean) owns one
exclusive resource. States are empty or full. A deterministic read returns
right and preserves the state. Its specification requires the full state
and permits *either* result and *either* post-state. The only other action
is the scheduler. There are no pure instructions or region axioms.

Here is the entire unrefined calculation, in pseudocode. The stoup is
the current exit label.

```text
branch(b) = case b of left => loop forever | right => jump to stoup ()
direct    = b := read (); branch(b)
bound     = b := read (); let stoup' = stoup in branch(b) with stoup'
```

One reverse stoup β under action congruence suffices. At `wide`, the
continuation can jump from any post-state. At `tight`, it must return
the full state with no tokens or obligations. Each *whole region* can
retain that fact by the read-only invariant rule. The action congruence
must also cover a right return from the empty post-state. The resource
has already been consumed by the precondition, so it cannot be in the
residual frame. The typing rule `roInv` has no corresponding rule that
strengthens the exit of an equation. This explains the failure of the
direct proof. Excluding **all** alternate derivations takes more work.

### Why no detour works

The proof interprets the pinned syntax in an auxiliary test. Its bit is
a proof device. It is absent from the machine and the two identical
denotation trees.

1. Follow the right result of an action. At a read, also inspect the
   continuation at left. Set a bit if a stoup binding there has a body
   that loops before reaching its bound label. This test survives
   substitution for the outer stoup. The two regions return the same
   unit with bits false and true respectively.
2. Typed returns satisfy the exit at the original part. Total returns
   have a clear bit. Equated returns may disagree on the bit only
   when that very exit also admits a part obtained by removing a
   **nonempty base resource**. Action congruence can hide a difference
   because the specification permits the empty post-state. At `tight`
   there is no such smaller part.
3. Prove the typing and equality properties together for every rule.
   Substitution composes tests, bits combine by disjunction, and loops
   use least iteration. The comparison is preserved by transitivity,
   framing, label composition and iteration. The typing invariant
   handles total loop variants, read-only laws and both effect transfer
   rules. Choosing left for the unconstrained binary ghost choice also
   validates the extra determinism inference.

The [proof files](../../../Silmaril/Proofs/SSA/RestrictiveExits) follow
Krishnaswami's `lean/SSA/Conc/{Term,Subst,Rules,MetaRules,Embed,SameTree}.lean`.
`Interpretation`, `Invariant`, `Comparison` and `Rulings` prove the
structural facts. `Iteration` adapts the ordinary least iteration from
Silmaril's Conservativity proofs. `Selection`, `InnerLaws` and
`TestRules` check `CLaw` and `CStep` and induct over actual derivations.
`Machine` and `Effects` check the instance, reusing the three predicates
of `lean/SSA/Std/Eff.lean`. `Endpoints` builds the positive derivations.
`Separation` and `Formula` exclude the restrictive equations.

### Scope of the negative result

For the inner flag, `inner` even has a constant formula denoting the empty
part. For the outer flag, [`outer`](../../../Silmaril/SSA/RestrictiveExits/Formula.lean)
uses formulas indexed by two distinct names. `formulas_inhabited` supplies
a pair. Every inhabited value context has an environment supported by
at most one name. An equivariant family evaluated there cannot pick two
distinct names (`no_family`). Thus the outer laws requiring such a family
have no applicable instance there. The remaining outer laws preserve the
test directly. This proves failure in the general class of `ThrModel`
instances. It leaves outer lifting in models with richer formula families
undecided.

The example uses a valid but imprecise specification, a singleton
location sort and a potentially divergent branch. It does not settle
lifting with the standard heap specifications and axioms, two total
typings, or a larger set of region laws. The [standard result](#s8-for-standard-heap-code)
above covers state-changing code without allocation, using both `roInv`
and equality-based effect transfer. The source asks a
separate sequential question. Its `Ref.Der` in `lean/SSA/Ref/Sound.lean`
has additional rules including `fixSim` and `exhaleInhale`. This induction
over `CDer` gives no negative result for `Ref.Der`.

## Public import example

The [example module](../../../Silmaril/SSA/RestrictiveExits/Examples.lean)
checks the following comparison as well as the shared typings.

```lean
module
import Silmaril.SSA.RestrictiveExits.Counterexample

open SSA SSA.Ref Silmaril.SSA.RestrictiveExits.Witness
open scoped ProdAlg

example (b : Bool) :
    CDer specs (effects outer) (noAx outer)
      (.eqReg b (wide outer) (direct.emb outer) (bound.emb outer) (input outer)) ∧
    ¬ CDer specs (effects outer) (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨wide_eq outer b, separate b _⟩
```

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RestrictiveExits.StoreClient +Silmaril.SSA.RestrictiveExits.Examples
make check CHECK_TARGETS='+Silmaril.SSA.RestrictiveExits.StoreClient +Silmaril.SSA.RestrictiveExits.Examples'
lake env leanchecker --fresh Silmaril.SSA.RestrictiveExits.StoreClient
lake env leanchecker --fresh Silmaril.SSA.RestrictiveExits.Examples
```
