# When can a live child distinguish a forgotten name?

**Infinitely many marks transfer on one run if introducing private
feedback names consumes a well-founded rank.** The parent may iterate
forever and children can outlive every round. Without this condition,
a failure would force an infinite sequence of marked tests, each
distinguishing a single name swap at a return with live descendants.

**Neel Krishnaswami** poses (O) in [*ssa-v2*][credit],
`notes/concurrent/refinement.md` §4.15 at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41` (blob
`4d18f2a5fea0b57d231e8483983f94e88c57587e`). He revises the script
argument at `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`
(blob `a807e378862b1a9f9ef29bde137a06f81459f8ec`). His
[unrestricted law][law] remains open. The induction, separation
theorems and certificate below are independent proofs over his
standard SC heap with binary choice.

The [fresh observer test](observer-world.md) reduces failure to one
context rejecting every atom outside its initial reservation. It also
shows why the shared table matters in (O-env).

## Apply the result

Use the original [semantic square][square]. At every invariant
entry the source body `c` followed by `id + τ` agrees with the
target body `d` at the image. Both bodies are valid on runs.
At the **same part** `p`, take two admitted inputs `x, y` with
`τ x = τ y`. Start with a known, sound pool and a reservation
supporting both inputs and the parameters. Change only the thread
running `c† x` to `c† y`, keeping all peers and the observer fixed.

| [Public API][api] in `SSA.Designated.SC.Std` | Conclusion |
| --- | --- |
| `founded_of_contactRank` | Discharge the induction condition `Founded` using only single-round returns. |
| `infs_same_image_of_founded` | Preserve `Infs` in this pool. Only `(x,p)` needs the induction condition. [Endpoint divergence][image] already transfers unconditionally. |
| `unif_of_founded` | Compare `c† x` with `d† (τ x)` in the full open equality with the given exit post, validity and joint stuckness. |
| `infs_same_image_chain`, `unif_or_separatingChain` | Extract the [separating tests][tests] if (O) or the open equation fails. |

For the [rank certificate][defs], track a finite set of names at
each input and part. Include every input name outside the parameters,
image and part. Use only names from the parameters, input or part.
Rank never increases on a return or a renaming fixing the parameters.
If a return adds a name to the tracked set, rank must decrease.
The rank takes values in any preorder with well-founded strict order.
There is no bound on ordinary returns, internal turns, or time to a mark.

[`Back.fixed`][pool] checks a restriction on return values by
remapping the leaves of **one** body. `Back.path` shows that every
batch return follows a path of single-round returns under the square.
A [contact][contact] requires a name outside the reservation at
the start of the batch. Thus `Rank.drops` gives strict decrease for
each contact. The more general `Founded` test lets each fixed context
choose arbitrarily late batch lengths and recurse only on contacts
at those lengths.

## What a counterexample must show

1. Start at the successful entry. Follow finitely many source
   returns and renamings fixing the parameters. There is **one**
   fitting named context and a threshold. For **every** batch length
   above or equal to that threshold there is a marked handoff with a
   live descendant and an infinitely marked extension. Every such
   extension exposes some private name before either side forgets it.
2. At that **same returned input and part**, exchanging one forgotten
   name for a fresh one changes infinite marking. Neither atom was in
   the initial reservation of this batch. The swap observer may know
   both. All projected finite batches still agree in the open order.
3. Select a length greater than the stage index. The returned entry
   itself loses infinite marking on projection, so repeat from there.

The [permutation proof][perm] transports comparisons from the
original input through a finite product of swaps. If none separates,
fresh probes give a legal guess for the projected observer.
[Suffix replacement][step] changes only the parent in the merged
pool. In the opposite case the [reverse order][extract] turns a
separating swap into the next marked test. Finite outcome branching
is used to rule out divergence as the cause of separation.

The atom exposed along a suffix and the atom detected by the swap
may differ. The tests in successive stages may use different
observers, reservations and executions. The chain gives **no**
single execution realizing all its stages. The remaining question is
whether a valid standard-heap square can sustain these separating
contacts indefinitely. The proof does not implement the revised
script argument for private table entries and the infinite join of
rounds. See also [script assembly][scripts] and the [lock example][lock]
showing why fair turns and unbounded finite demands cannot replace
one infinitely marked run.

## Run the client

The [detached sender][ex] has rank one at entry and zero once the
parent remembers the child ID. This works for **any** projection.
The client applies the theorem even where the projected pool fails
the recurrence test.

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/contact-descent.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.LocalDivergence.Runs.Descendants.Example.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.Descendants.Example.Thms

namespace SSA.Designated.SC.Std.LockBudget
open Nom SepAlg Pool UniformSwap.Contact.Descendants
open scoped Pointwise ProdAlg
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

-- All entries of the sender have a certificate, even perpetual service.
theorem entries (x : Child.Input ℕ) (p : SplitJoin.Owned) (mem : (x, p) ∈ Child.invariant ℕ) :
    Founded (model ℕ).Mt (thr ℕ).sem names Child.source Child.erase (x, p) :=
  founded_of_contactRank Child.square (Child.contactRank _ _ _) mem

example : (poolEqRuns ℕ).Rel (Machine.namesPost ∅) (fun _ => ∅) names
      (Tree.dagger Child.source (.inl .extra)) (Tree.dagger Child.target (.inl .extra)) (share false) ∧
    ¬ Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem names
      (Tree.dagger Child.target (.inl .extra)) (share false) :=
  ⟨unif_of_founded Child.square subset_rfl (supp_subset fun _ _ => rfl)
    (entries (.inl .extra) _ rfl) ⟨rfl, start.part⟩, Child.not_recurrent (.inr rfl)⟩

-- Change the parent's remembered ID. The original child can still be live.
example {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} [MulAction (FinPerm ℕ) E.Q]
    {D : Finset ℕ} {σ : Config} {t i j : ℕ} {q : E.Q}
    (base : names ⊆ D) (hi : i ∈ D) (hj : j ∈ D)
    (ht : σ.pool.val t = some (Tree.dagger Child.source (.inr i), emp))
    (hk : Known E D σ q) (hs : Sound (model ℕ).Mt (thr ℕ).sem E (D, σ, q))
    (yes : Infs (model ℕ).Mt (thr ℕ).sem E D σ q) :
    Infs (model ℕ).Mt (thr ℕ).sem E D (σ.setThr t (Tree.dagger Child.source (.inr j)) emp) q := by
  have knownId (k : ℕ) (h : k ∈ D) : supp (Sum.inr k : Child.Input ℕ) ⊆ D :=
    supp_subset fun π fix => congrArg Sum.inr (fix k h)
  exact infs_same_image_of_founded Child.square base (knownId i hi) (knownId j hj)
    rfl rfl rfl ht hk hs (entries (.inr i) _ rfl) yes

end SSA.Designated.SC.Std.LockBudget
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[api]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Descendants/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Descendants/Defs.lean
[pool]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Descendants/Thms.lean
[tests]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Descendants/Defs.lean
[perm]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Descendants/Permutations.lean
[step]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Progress.lean
[extract]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Descendants/Extract.lean
[ex]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Descendants/Example/Thms.lean
[contact]: observer-contact.md
[image]: same-image.md
[scripts]: pool-scripts.md
[lock]: lock-budget.md
