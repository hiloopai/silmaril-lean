# Can arbitrarily many lock signals replace one infinite run?

**No, even for a valid uniformity square with a permanently unjoined
child.** One named observer can complete any finite number of the
same three moves. From the budgeted input, every run that marks once
has a finite bound on its remaining marks. Both actors can keep
running. From the other input, one run marks forever. **No square
on this source can identify these two inputs.**

**Neel Krishnaswami** poses (O) in [*ssa-v2*][credit],
`notes/concurrent/refinement.md` §4.15, “Unif at the pool”, at
`014e1d3abdbd796da37553646f2c993516745ff8` (file blob
`f70d30edfe396b185e2fa7d17abc29e6808f0c64`). This section is unchanged
at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. The semantics, nominal
pool order and feedback rules are his. The programs and proofs here
are independent. They use his standard SC heap **with binary choice**.

## The two runs

In the [program][defs], lock 0 protects location 1, initially zero.
Parent 2 gives its half-share to a child, detaches and repeatedly
makes binary choices, ignoring the replies. The source remembers the child's
ID across feedback. The projection forgets it. Only the child can
signal. The observer owns the other half-share.

- From `count 0` the child can increment its budget, try it and
  either commit or restart. After commitment each acquire, write of
  one and release spends one unit. At zero the child keeps flipping.
- From `extra` the child can choose `count 0` or serve indefinitely.
- One fixed periodic word asks for a **marked** acquire of a payload
  equal to one, a quiet reset to zero and an unmarked release. The
  observer has three states and creates no names.

The [upper bound][limit] counts remaining sends plus at most one
signal in the lock. A mark consumes that signal. Two sends without
an intervening read can lose a signal. The proof covers every fresh
child ID and every interleaving, even before detachment.

## Proof index

Import the [theorem header][api]. The names below are relative to
`SSA.Designated.SC.Std.LockBudget`.

| API | What it proves |
| --- | --- |
| `Child.square`, `Child.known`, `Child.sound` | The original [body square][square] at every invariant entry and a fitting, known, sound test pool. The invariant gives the entering parent the half-share and the resumed parent the empty part. |
| `Child.completed n`, `Child.after_mark`, `Child.noncompact` | Finish all three moves of each of the first `n` blocks. No run from the budgeted entry has infinitely many marks, even with the observer free to move without a script. |
| `Child.counting`, `Child.not_recurrent` | From **either** mode, [one path][path] can alternate parent and child forever with a constant reservation. Every position permits arbitrarily many future marks but no infinitely marked run. The path eventually leaves every orbit of the whole pool. |
| `Child.service_cycle`, `Child.unlimited` | From `extra`, choose perpetual service. Repeat a [block][turns] with a parent turn, child signal and mark at every index. |
| `Child.forgets`, `Child.not_joined`, `Child.same_tree` | Name retention and the join check fail. The two loops of the exhibited square nevertheless coincide as trees at corresponding inputs. |
| `Child.unif`, `Child.distinct_images` | For **any** semantic square with this source, obtain the full open equation, including validity and joint stuckness. If both modes are admitted at the half-share, their images differ. [Proof][child-square] uses the [private swap test][swap]. |

After any finite marked prefix constructed by `Child.completed`,
parent and child each have a self-loop and the observer is disabled.
Alternating these turns satisfies scheduling fairness between the two
actors. Even taking both turns at every counting position cannot make
the observer's acquire possible there. These are explicit schedules.
There is no probability law or fairness premise on choice outcomes.

### Independence in the open order

For the sender **alone**, `capacity` gives the exact maximum number
of marks at a committed budget. [`agree`][agreement] compares the
two initial modes for **every** fitting named start, including
arbitrary tables and tokens. The exact endings, coverage, divergence
at each observer state and joint stuckness coincide. `order` proves
strict inclusion in the five-clause order `LeRet`. Only `Infs`
distinguishes the modes. This all-observer comparison of the four
clauses is for the one-thread programs.

A reusable [cutoff theorem][cuts],
`SSA.Pool.RunLimit.divAt_cutOff_of_divergent`, transfers divergence at
the same observer endpoint to **every sufficiently long** cutoff.
Each changed continuation must enable autonomous divergence in any
fitting pool containing it. Unchanged continuations need no such
proof. `divAt_cutOff_bot` specializes this to bottom. In this example
every cutoff of `extra` with the [chosen fallback][fallback] is
reachable by internal steps from `count 0`.

## The remaining implication

For arbitrary valid bodies `c, d` and supported map `τ`, assume the
original semantic square at **all** invariant entries. At the same
part `p`, take two admitted inputs `x, y` with `τ x = τ y`. In a
known, sound pool with the parameters and both inputs supported by
the reservation, does `Infs` persist when one thread changes from
`c† x` to `c† y`? The [divergence clause][image] and the [case of
orbit recurrence][recurrence] are proved. Unrestricted (O) remains
open. [Induction on live contacts](contact-descent.md) gives a
single-round test that applies here even when recurrence fails.

Here the source loop ignores the spelling of every remembered ID.
So the private swap necessary for failure cannot distinguish it.
In particular the exhibited map retains the mode. The example
excludes deriving recurrence or compactness of a receiving pool
from validity and the square alone. It does **not** exclude transferring
an infinitely marked source run by matching whole rounds and their
live descendants, as Krishnaswami's script argument proposes.

## Run the client

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/lock-budget.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms

namespace SSA.Designated.SC.Std.LockBudget
open Nom Pool PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

-- Keep one word and a single reservation at the initial position.
example : Many scheduled (names, Child.entry (.count 0), ⟨.wait, [], 0⟩) ∧
    ¬ scheduled.Inf (names, Child.entry (.count 0), ⟨.wait, [], 0⟩) :=
  ⟨Child.noncompact.1, fun h => Child.noncompact.2 ((replay named word).inf rfl h)⟩

-- Take both turns at each position of one escaping path.
example {D x} (path : Child.Counting .extra D x) (i : ℕ) :
    system.SReach (D, x i, .wait) (D, x (i + 1), .wait) :=
  (Relation.ReflTransGen.single (path.parent i).step).tail (path.child i).step

-- Even the entry with an infinitely marked run fails the recurrence guard.
theorem perpetual :
    Infs (model ℕ).Mt (thr ℕ).sem observer names (Child.entry .extra) .wait ∧
    ¬ Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem names
      (Tree.dagger Child.target (.inl .extra)) (share false) :=
  ⟨Child.separated.1, Child.not_recurrent (.inr rfl)⟩

-- Apply the open law at that same entry with the original post.
example : (poolEqRuns ℕ).Rel (Machine.namesPost ∅) (fun _ => ∅) names
    (Tree.dagger Child.source (.inl .extra)) (Tree.dagger Child.target (.inl .extra)) (share false) :=
  Child.unif Child.square subset_rfl (supp_subset fun _ _ => rfl) ⟨rfl, start.part⟩

end SSA.Designated.SC.Std.LockBudget
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/LocalDivergence/Runs/LockBudget/Defs.lean
[api]: ../../../../Silmaril/SSA/LocalDivergence/Runs/LockBudget/Thms.lean
[limit]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/Limit.lean
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[path]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/ChildPath.lean
[turns]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/ChildTurns.lean
[child-square]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/ChildSquare.lean
[swap]: run-limit.md
[agreement]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/Order.lean
[cuts]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/Cuts.lean
[fallback]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/LockBudget/Approx.lean
[image]: same-image.md
[recurrence]: recurrence.md
