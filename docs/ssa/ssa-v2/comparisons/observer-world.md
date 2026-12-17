# What must move when a feedback input keeps a private name?

**The shared table must move with the observer.** A lock can constrain
the observer's next move by the name in its payload, even if neither
its formula nor the thread's resources mention that name. With the
table included, a one-way test with **one fresh atom** suffices for
the unrestricted standard-heap feedback equation. Whether every
semantic square passes that test remains open.

**Neel Krishnaswami** gives the semantics, the [feedback rule][law]
and the proposed arguments in [*ssa-v2*][notice],
`notes/concurrent/refinement.md` §4.15. The (O) and (O-env) outline
is at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193` (blob
`5039a812e530d644aed37ffcac6dadf61145704e`). The review including
(E1) is at `6c4d10a5469c7167da77163bcb62081540d55578` (blob
`f95eed13b542193a8eb8c6601efa582c4444e0be`). The proofs and
test program here are independent and use his SC heap with binary
choice. The program uses no choice operation.

## The quantifiers

Take the original [square][square] for bodies `c, d` and map `τ`.
At a source invariant entry `(x,p)`, a [test][test] gives a fitting
singleton pool for `c† x` with observer `E`, table `T`, observer
state `q` and reservation `D`. The observer is named over `G ⊆ D`,
which also contains the body parameters, the root ID and the names
of its run token. Choose `i` in the support of `x` outside `G`, the
support of `τ x` and the support of the **whole** part `p`.

If this start admits a run with infinitely many marks, try any one
`j ∉ D`. Keep `x`, `p`, the root, its token and `E` fixed. Use
`insert j D`, `π • T` and `π • q`, where `π` swaps `i` and `j`.
Does this start admit a run with infinitely many marks? The answer
is independent of the choice of `j`. No fresh atom has to remain
unused throughout the original run.

| [Standard API][api] in `SSA.Designated.SC.Std.ObserverWorld` | Result |
| --- | --- |
| `projected` | (E1) for **any** permutation fixing the parameters pointwise, the image and the part. Both inputs fit the reservation. The projected bodies agree on all five observations with the original post. |
| `endpoint` | (O-env) for `DivAt` with the table and endpoint transported. Both starts use `insert j D`. No marked-run hypothesis. |
| `legal`, `probe_iff` | The moved start is known and sound. A response for one fresh spelling gives a response for every fresh spelling. |
| `alternative`, `infs_same_image` | If the equation fails, some entry of the **same** invariant admits a test rejecting **every** fresh spelling. Ruling out such a test proves (O) in arbitrary known, sound pools with both inputs supported. |
| `moved_of_le`, `criterion` | Conversely, a rejection refutes forward loop refinement at the **test entry itself**. Excluding these witnesses for every square is equivalent to the original `(poolEqRuns 𝔸).Unif`. |

The [earlier swap test][contacts] permits both atoms as permanent
observer parameters. Here neither is permanent and the substitute
is outside the entire starting reservation. At a [live return][step],
split off all peers into the [changing state of a named observer][carry].
Conjugating the test back changes only the input. The reverse body
square and forward finite comparison restore soundness in the
combined pool. Repeat for the finitely many private names, each time
reserving one new spelling. The [feedback proof][advance] advances
to an actual mark before using coinduction. It imposes no join,
recurrence, scheduling fairness or bound on the number of rounds.

For the [marked-run construction from compatible scripts](feedback-mark-limit.md),
see §4.15 (T5), including a test with a detached child.

## Why holding the table fixed fails

In the [lock test][example], lock 0 protects location 1 with formula
`ptAny 1`. Root 2 owns half the lock and immediately feeds its input
back forever. The map erases the input. Both loop trees are bottom,
and the square holds at every part. The other half belongs to a
named observer. It accepts exactly the expected payload, then takes
marked quiet moves forever. Both matching and mismatching starts
fit and are sound.

| Loop input | Stored atom | Expected atom | Infinite marks and divergence at the acquired state |
| --- | --- | --- | --- |
| 3 | 3 | 3 | Yes |
| 3 | 3 | 4 | No |
| 3 | 4 | 4 | Yes |

`Payload.infs_iff` and `Payload.divAt_iff` prove exact criteria for
all three inputs. Bottom also diverges at the **waiting** state.
This refutes the reading of (O-env) that varies only `q` at an
arbitrary fixed table. It leaves (O), the corrected test and
unrestricted uniformity intact. The [token and value laws][tok]
allow this payload. The test assumes no history of prior receipts
or creation of the private atom inside a round.

## Run the client

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/observer-world.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
m=Silmaril.SSA.LocalDivergence.Runs.ObserverWorld
make check CHECK_TARGETS="+$m.Thms +$m.Payload.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Thms
import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Thms

namespace SSA.Designated.SC.Std.ObserverWorld
open Nom SepAlg Pool
open scoped Pointwise ProdAlg
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned
open LockBudget (names share)
open Payload

noncomputable def test : Test ∅ Payload.body erase 3 (share false) where
  env := observer
  action := inferInstance
  fixed := names
  names := insert 3 names
  table := table 3
  root := 2
  token := none
  state := .inl 3
  atom := 3
  base := Finset.empty_subset _
  sub := Finset.subset_insert _ _
  input := by simp [supp_name]
  hidden := private_pair.1
  named := named
  id := by simp [names]
  tok := supp_subset fun _ _ => rfl
  start := start (Finset.subset_insert _ _) (Finset.mem_insert_self ..) (Finset.mem_insert_self ..)
  fit := LockBudget.fits_payload (.name 3) _

-- Same input and lock table. Only the observer expects a different value.
example : ¬ Infs (model ℕ).Mt (thr ℕ).sem observer (insert 4 test.names) (pool 3 3) (.inl 4) :=
  separated.2.2.1

-- Corrected test at every fresh spelling, using the forward order.
theorem response (j : ℕ) (hj : j ∉ test.names) : test.moved (model ℕ).Mt j := by
  refine moved_of_le square trivial test hj ?_ separated.2.1
  rw [silent, silent]
  exact LeR.refl (ValidRuns.bot _ _ _ _)

-- E1 needs neither a fitting table nor a proof of loop uniformity.
#check projected
#check endpoint
#check infs_same_image
#check criterion
end SSA.Designated.SC.Std.ObserverWorld
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[test]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/FreshWorld/Defs.lean
[api]: ../../../../Silmaril/SSA/LocalDivergence/Runs/ObserverWorld/Thms.lean
[contacts]: contact-descent.md
[step]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Progress.lean
[carry]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/FreshWorld/Carry.lean
[advance]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/FreshWorld/Advance.lean
[example]: ../../../../Silmaril/SSA/LocalDivergence/Runs/ObserverWorld/Payload/Thms.lean
[tok]: ../../../../Silmaril/SSA/KrishnaswamiTokNamed/Std/TokNamed/Thms.lean
