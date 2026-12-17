# When do successive replacements give one infinitely marked pool run?

A test of an **open** batch can look beyond the feedback return. The
square supplies a reply to the whole test. If the surviving threads of
each reply admit the next test, the returned pools can be joined into a
single run with infinitely many original observer marks. Children may
outlive arbitrarily many returns.

**Neel Krishnaswami** proposed the argument in [*ssa-v2*][notice],
`notes/concurrent/refinement.md` §4.15, “Unif at the pool”, (T5) at
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`. He developed the SC
heap, the order on runs and the feedback rule. This independent proof
uses his standard heap with binary choice. It proves the limit and
a conditional form of (O). **Extraction of compatible tests from an
arbitrary source run remains open.** The T1–T5 here belong to the
pool argument. The invariant-safety questions of §7.14 are separate.

## What a test has to show

Let `c` and `d` be the two bodies and `τ` the input projection in
the original [semantic square][square]. Start at a known, fitting
pool with a supported invariant input `x` at part `p`, and target
loop `d† (τ x)` at the root. Keep the table, token and all peers.

| [API][api] in `SSA.Designated.SC.Std.ScriptLimit` | Evidence and result |
| --- | --- |
| `Query.reply` | Give a visible finite or infinite [script][scripts] run by an open batch of `c` with its result projected. The square gives one play by the corresponding batch of `d`. Finite coverage fixes the last cursor. On streams, successive permutations agree on names already exposed. |
| `Reply.infs`, `Cut.land` | Back the letters with steps of the actual peers and observer. Either continue forever with infinitely many outside marks or stop just before a projected feedback result is collected. Only letters before the cut require backing. |
| `Reply.landing_unique`, `Cut.fresh_input` | Reconstruct the entire new pool from the core after collection, the result, part, token and peers. Recover an invariant preimage whose names outside the parameters, image and part avoid any prescribed finite set. |
| `assemble`, `Plan.infs` | Either supply compatible plays or offer source tests that work for **every** reply. At a return the new site must satisfy the next phase predicate, which can inspect the whole pool. |
| `Plan.same_image`, `PlansAt.equation` | One plan gives the marked case of (O) for all supported invariant inputs with the same image and part in that known, sound context. Plans at every fitting named, infinitely marked source test of an entry give both validities and both directions of all five observations there. |
| `Renewal.plan` | A sufficient condition using only finite source offers. A phase depends on observer state, projected input and part. Tests must renew the phase in **any** fitting, known pool at that phase. |

The [definitions][defs] exclude every feedback collection from the
backed prefix. The backing has no target loop continuation to execute.
At the cut, [reconstruction][land] undoes collection and pending
returns, binds the selected trees and restores the peers. The
scheduler may reserve fewer names than the next site. The pool and
observer themselves match exactly.

A plan specifies recurring positions where a mark is due. Passing
one or more such positions requires at least one `outside = some true`
before that cut. [Finite induction][marks] reaches an actual mark
before the coinduction restarts. Script reads, sibling steps and
feedback returns cannot supply fictitious marks. There is no fairness
assumption or uniform bound on the wait.

## Why the next test may depend on a detached child

In the [checked example][example] the parent remembers the ID of a
child after giving it half a lock and detaching. The projection erases
that ID. The [body square holds][budget]. Two reachable sites share
the parent, projected return, part, table, reservation, tokens and
observer state. Only the child tree changes. `Example.shared_query` exhibits both as
landings of **one source offer**, with the same one-line return and
identity permutations. Both replies fork, detach, take one turn of
the child and return. Neither needs a step by a peer or the observer.

- A perpetual sender supports an endless marked offer for every batch
  length. `Stutters.stream` extracts it by cutting a sound execution
  and skipping the idle root's turns.
- A counting child can fund any finite number of marks on the same
  periodic observer word. It has no infinitely marked run even with
  unrestricted scheduling. `Contrast.no_plan` excludes every plan
  there. `Contrast.no_renewal` excludes even the positive site from
  every renewal predicate of the restricted form above.

`Contrast.allows` uses uniqueness of the landing to hand over to the
service plan. `Contrast.blocks` gives a reply to the *same* query
that cannot advance into **any** plan at any phase. Changing the
reservation or the preimage cannot salvage that reply. This result
concerns the one-line test. It places no restriction on a test with
a suffix that distinguishes the two children.

`LockBudget.Child.same_tree` proves the two closed loops agree. The example limits an
argument using just the visible return or arbitrarily long finite
prefixes. It does **not** refute Unif or (O). To conclude the
unrestricted rule, one must still preserve future contacts between
private inputs and surviving children when constructing each test
and its successor. Freshening a preimage at a single cut does not
establish this. See also the [fresh-name observer test][world].

## Run the client

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/feedback-mark-limit.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
m=Silmaril.SSA.LocalDivergence.Runs.ScriptLimit
make check CHECK_TARGETS="+$m.Thms +$m.Example.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Thms

namespace SSA.Designated.SC.Std.ScriptLimit
open Nom Pool SepAlg Example
open LockBudget (Config Phase names system observer)
open LockBudget.Child (Input invariant source target erase)
open scoped Pointwise ProdAlg
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

-- The very same parent and part work in one pool and fail in the other.
theorem different_futures : ∃ D good bad, Contrast D good bad ∧
    system.Inf (D, good, .wait) ∧ ¬ Service 1 (site D bad) := by
  obtain ⟨D, good, bad, h⟩ := Example.contrast
  exact ⟨D, good, bad, h, service_plan.infs LockBudget.Child.square h.goodEntry (h.test 1),
    h.no_plan service_plan⟩

-- A phase test that ignores the child cannot certify even the serving pool.
example {D : Finset ℕ} {good bad : Config} (h : Contrast D good bad)
    {F : ℕ → Phase → Input Unit → Owned ℕ → Prop} (init : Site.observed F erase 0 (site D good))
    (due : ℕ → Prop) : ¬ Renewal (E := observer) (invariant ℕ) names source erase due F :=
  h.no_renewal init

-- Choose the serving reply at the unmarked launch, then use an endless offer.
theorem launch_marks : system.Inf (names, LockBudget.Child.entry .extra, .wait) := by
  obtain ⟨w, _, _, _, _, _, _, yes, _, h⟩ := Example.shared_query
  obtain ⟨a, step⟩ := h.allows yes
  let P := fun i v => (i = 0 ∧ v = launchSite) ∨ Service i v
  apply assemble (P := P) (due := (0 < ·)) LockBudget.Child.square.right
    (fun i => ⟨i+1, Nat.le_succ i, Nat.zero_lt_succ i⟩) _ launch_entry (.inl ⟨rfl, rfl⟩)
  rintro i v (⟨rfl, rfl⟩ | ⟨z, side, _, offer, read, marks⟩) e
  · refine ⟨w, a, ?_⟩
    rcases step with inf | ⟨k, j, lt, credit, next⟩
    · exact .inl inf
    refine .inr ⟨k, j, lt, credit, fun σ land => ?_⟩
    obtain ⟨U, x, sub, image, inv, serve⟩ := next σ land
    exact ⟨U, x, sub, image, inv, .inr serve⟩
  obtain ⟨b⟩ := Query.reply LockBudget.Child.square e offer
  exact ⟨z, b, .inl ⟨side, read, marks⟩⟩

-- This query does not force the continuation, even with no mark due at first.
example {D : Finset ℕ} {good bad : Config} (h : Contrast D good bad)
    {w : Query launchSite (Input Unit)} (counting : Lands w D bad)
    (len : ∀ i, w.word.active i ↔ i < 1) {due : ℕ → Prop}
    {P : ℕ → Site observer (Input ℕ) → Prop}
    (plan : Plan names (invariant ℕ) source target erase due P) :
    ¬ (∀ a : Reply w target erase, a.advances (invariant ℕ) due P 0) := by
  obtain ⟨a, reject⟩ := h.blocks counting len
  exact fun ok => reject _ _ 0 plan (ok a)

#check Cut.land
#check Cut.fresh_input
#check assemble
#check Plan.same_image
#check PlansAt.equation
end SSA.Designated.SC.Std.ScriptLimit
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[defs]: ../../../../Silmaril/SSA/LocalDivergence/Runs/ScriptLimit/Defs.lean
[api]: ../../../../Silmaril/SSA/LocalDivergence/Runs/ScriptLimit/Thms.lean
[scripts]: pool-scripts.md
[land]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/ScriptLimit/Landing.lean
[marks]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/ScriptLimit/Marks.lean
[example]: ../../../../Silmaril/SSA/LocalDivergence/Runs/ScriptLimit/Example/Thms.lean
[budget]: lock-budget.md
[world]: observer-world.md
