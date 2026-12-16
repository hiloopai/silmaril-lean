# Autonomous divergence of a concurrent SSA pool

**Neel Krishnaswami** designed the pool calculus and locality condition
in *ssa-v2*. See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033` and attribution.
The characterization and proofs below are new Silmaril work. They use his
I9 (`lean/SSA/Par/Acts.lean`) and the pool with resource ownership
(`lean/SSA/Thread/PoolParts.lean`, `PoolEnv.lean`).

**Forward divergence fails for unrestricted feedback projection, even
when every machine action is local.** The [counterexample](#counterexample-with-a-shared-lock)
has equivalent projected rounds. Iteration separates them without a
single environment move. The positive results below explain why such
an example needs infinite branching at a live instruction. See
[directly typed standard labels](#directly-typed-standard-labels)
for the effect of ghost instructions and the inner equation rules.

## What must stay fixed on an infinite run?

After the last environment move the configuration and its known names
suffice to determine divergence. Every step may use its own compatible
environment resource, provided its names are already known. The table,
outbox, tokens, resources of the individual threads and their trees all
remain in the configuration. No bound on forks or lock operations is needed.

Import [Silmaril.SSA.LocalDivergence.Thms](../../../Silmaril/SSA/LocalDivergence/Thms.lean).
Names below have prefix `SSA.LocalDivergence`.

| Declaration | Contract |
| --- | --- |
| `autonomous` | System on known names and configurations, with no environment moves and the pinned bottom predicate |
| `step` | Replace the frame of a fresh turn, keeping the actor, fresh set, updated known names and exact successor configuration |
| `edge` | Characterize a turn beside the fixed environment by an autonomous step and equality of the environment states |
| `suffix` | Equivalence of the two greatest fixed points for divergence |
| `divAt` | Exact factorization into a finite reach to the specified state and autonomous divergence there |

The hypotheses are W1 (support of a join is the union), locality of
**every** machine action and a good initial pool. For the suffix, the
known names must support the pool and include the names of the frame.
For the prefix use `Pool.Known`, which also requires a named environment.
No fairness, finite branching, equivariance of the machine or name
retention by a feedback map is required.

In a base step the actor is safe at its own part with empty frame.
Locality transports its outcome to the new whole. The two sets of
learned names can differ inside the set already known. At a fork,
freshness for the known names rules out a run token collision even in
the new whole. Goodness propagates along the reconstructed steps.
Coinduction preserves a single divergence witness, including finite
arrival at a thread at bottom.

This result concerns a fixed pool. Changing the frame leaves the
shared table and all earlier children unchanged. Comparing different
pools produced by [projected feedback rounds](ssa-pool-comparison.md)
requires a separate argument. The [local example](ssa-local-pool-uniformity.md)
separates infinitely many marked moves and gives equal divergence there.

## Names on the interface between rounds

Distinguish the names reserved against allocation from a support of
the configuration. A known atom may have ceased to occur in the pool
while remaining in the environment. Can a loop whose entry still
remembers it transmit it to the environment?

Suppose `Pool.UnifHyp` and the forward projected one-round order hold
as in the [finite comparison](ssa-pool-comparison.md). At a supported
entry in the source invariant, reserve a finite set `R` of already
known names. Assume the initial table, thread id, projected
input, parameters, owned part and optional run formula are
supported away from `R`. The source input and the environment may
mention these names. Then on **every** finite prefix of the source
loop, a first mention in a label cannot be an output. In particular
a quiet change to a frame containing a reserved name does not let
the loop transmit it. This also applies at any finite time on an
infinite execution. It needs no bound on iterations or surviving children.

| Declaration | Contract |
| --- | --- |
| `step_support` | A good pool supported by `K` takes a fresh step allocating `B`. Its successor is supported by `K ∪ B`, independently of the support of the frame. |
| `first_output` | After a history of labels disjoint from `R`, the next label's `given` is disjoint from `R`. Only the target pool needs initial support away from `R`. |
| `only_inputs` | If every label's `names \ given` avoids `R`, all its names avoid `R`. |
| `loop_disclosure` | Instantiate `only_inputs` at the two loops using the forward order on their projected rounds. |

These new results use W1, persistence and no invention. The first
output test needs only finite coverage inclusion and target safety.
The observer remembers the last label and disallows further moves
after any mention of a reserved atom. It is named because these atoms
were reserved at the start. On the target, freshness prevents their
allocation. Internal lock and thread operations only rearrange resources
already in the pool. Krishnaswami's bound for a thread acting beside
another pool excludes invention at base actions. See
`lean/SSA/Thread/PoolNom.lean` and `PoolNomBeside.lean`.
The proof uses the public [finite history judgment](../../../Silmaril/SSA/PoolTraces/History/Thms.lean)
and [round comparison](ssa-pool-comparison.md#source-correspondence),
including the latter's attribution to Krishnaswami and Claude Fable 5.2.

This excludes a first disclosure by a result, join, acquire or destroy
when the atom was initially absent from the target table. It allows a
name to remain in an earlier thread's frame. It does not exclude an
atom delivered by an earlier release, or one already in a free lock
or stopped thread in the initial table. It constrains individual
histories and does not construct an infinite target history.

## A single boundary after the last move

Import [Stationary.Thms](../../../Silmaril/SSA/LocalDivergence/Stationary/Thms.lean).
Suppose the projected body of the source is below the target body
at every admissible entry, with the machine and invariant assumptions
of `Pool.UnifHyp`. Start the loops beside a named environment at the
same known names, owned part, table, thread id and optional run
formula. Suppose the source shows `DivAt` at a specified state `q′`
and the target fails to show it there.

`reachable_separation` produces **one** source configuration at `q′`,
reachable with the original id at a loop entry in the invariant.
`Separation` records the entry, goodness and knowledge, a stationary
source divergence and failure of the target even when permitted
further moves back to `q′`. Only the tree of that id changes on the
target side. The other threads, lock resources, run tokens, outbox
and owned parts stay fixed. The comparison is in this reached
**source** context. There is no claim that the original target
reaches it.

For this very context, `stationary_cuts` proves divergence of every
target approximation ending at bottom, independently of whether the
uncut target diverges. It uses `cut_order`, the forward full order
for the approximations. Under all-actions locality, `autonomous_cuts`
shows that a separation must distinguish the uncut target from
**all** these approximations without any environment moves or
dependence on the frame. The quantifier over approximations is inside
the choice of reached configuration. The hypotheses impose no
retention condition on the map or symmetry condition on the invariant.

The proof follows the source prefix, unfolding a finite number of
rounds only when necessary for the scheduled thread. The public
`sync_actor` lets a child run while the parent is at a right return.
For the parent, a step excludes bottom, so a finite unfolding exposes
its first node or exit. The target can absorb the entire temporary
source prefix by the projected finite comparison and replacement
inside a pool. After the last move, coinduction either transfers
divergence directly or finds a live return. Children of the original
thread cannot themselves return on the right. This is why switching
that one tree suffices.

The synchronization and switching arguments adapt Krishnaswami's
`lean/SSA/Thread/PoolSync.lean`. The other ingredients are
`PoolLoopCong4.lean`, `PoolReplace.lean` and the
[later finite comparison](ssa-pool-comparison.md#source-correspondence).
The stationary obstruction and the proof retaining reachability on
the source side are new. A cut may reach its artificial bottom, and
the choices witnessing different cuts may conflict. This reduction
alone neither establishes nor refutes unrestricted forward transfer.

## A coherent infinite run under finite branching up to renaming

Import [Orbits.Thms](../../../Silmaril/SSA/LocalDivergence/Orbits/Thms.lean).
`transfer_divAt` proves forward transfer under the projected order
and `Pool.UnifHyp` if `FiniteBranching M sem (X ⊕ Z)` holds.
Here `X` is the loop exit type and `Z` the **target** feedback type.
The hypothesis applies only to pool steps. At each good supported
configuration beside a known frame there must be a finite set
representing the possible successor configurations **and updated
known sets** up to finite permutations fixing the old known set.
Thus fresh names can have infinitely many spellings. The size of
the set can grow at every step. Environment moves can branch
arbitrarily. No locality, name retention, invariant symmetry or
quiescence of children is required.

`transfer_div` gives the stationary result inside an arbitrary
good pool. `limit_div` closes the gap between its finite bottom
cuts and the actual target loop. The proof keeps one pool whose
trees have not yet been bound to their continuations. Arbitrarily
large budgets still admit diverging cuts of **that** pool. Safety
allows only the distinguished thread to return a feedback value.
If that thread is at a return, either the actual pool is already
at bottom or a finite number of rounds exposes a node or an exit.
Subtract those rounds from its budget, leaving the other threads
untouched.

Now all cuts match the actual roots. Map their first steps back
through the common pool and rename successors to representatives.
Renaming preserves the frame, the environment state, all previous
names and the relation to the cuts. A finite set cannot be the
union of choices with individually bounded budgets if the available
budgets are unbounded. One actual successor therefore admits
arbitrarily late cuts again. Coinduction constructs a single
stationary divergence. The previous reduction handles the entire
finite prefix, even when other threads can diverge before it ends.

The construction uses `Pool.CutGE` and `Pool.PRel` from
`lean/SSA/Thread/PoolLoopCong.lean` and `PoolRel.lean`.
The limit and transfer proofs are new. The counterexample below has
infinitely many outcomes even modulo fresh renaming.

## Which steps can branch?

Import [Outcomes.Thms](../../../Silmaril/SSA/LocalDivergence/Outcomes/Thms.lean).
`finiteBranching` discharges the extra premise of `transfer_divAt`
if each successful `M.step a w = some O` returns a finite set `O`.
These are nominal outcomes. Individual fresh representatives can
still be infinite in number. There is no bound on the size of the
machine state, signature, return types, or formulas.

For a single configuration, `choices_at` needs `FiniteChoices` only
at the active instructions on the actors' own worlds. Persistence
transports each machine outcome to the empty frame. W1 lets us
erase the frame from the update to the known set. Representatives
of the same outcome avoiding the known names are related by a
permutation that fixes those names. The same permutation carries
the continuation and the rest of the pool to the required successor.
The pool has finitely many actors at each step.

`structural_orbit` gives a stronger result for each actor at a
structural node. The fresh set, learned set and successor have at
most one joint orbit. In particular, release can be derived
using different fractional lock shares. Precision fixes the
released resource. Cancellation fixes the remainder and flipping
its cell gives exactly the same part in either derivation.

This analysis adapts the reasoning about shares in Krishnaswami's
`lean/SSA/Thread/PoolSafe.lean` and uses the nominal representatives
of `lean/SSA/Nom/Restriction.lean`. The branching bounds are new.
Locality does not imply finiteness of the bare outcome set.

## A reachable obstruction without any finiteness assumption

Import [Critical.Thms](../../../Silmaril/SSA/LocalDivergence/Critical/Thms.lean).
Start with the boundary and the switched target in `reachable_separation`.
Assume just the projected round order and `Pool.UnifHyp` throughout.

1. `critical_of_separation` reaches a pool of this **uncut** target by
   finitely many actual turns and no environment moves. It gives a
   corresponding pool of unbound trees with the same parts, ids, table
   and tokens. All right returns at roots have been unfolded.
2. `Critical` records divergence for arbitrarily late cuts of this
   one pool. For **each** fresh successor there is a bound past
   which none of its cuts diverge. Here `LateCut` gives each
   pending continuation a budget at least as large as the specified
   lower bound.
3. `critical_choices` identifies **one** scheduled id, instruction,
   continuation and part. For any finite collection of its nominal
   outcomes and any lower bound, a fresh step outside the collection
   admits a diverging cut of at least that size. The choices occur
   on the world of that actor alone.
4. `critical_infinite` shows the corresponding uncut configuration
   fails `FiniteChoices`. This is a condition on a reachable node.
   Infinite branching elsewhere in the signature is irrelevant.

If there were no such critical state, normalization and one actual
step preserving all the cuts would always be possible. Coinduction
would then prove uncut divergence. At the critical state there
are finitely many ids. One of them must allow steps at arbitrarily
large budgets. Structural determinacy rules out every table node.
For a machine step, equal nominal outcomes transport late divergence
back to the same successor. Each outcome therefore has its own
bound, as does any finite list.

These new proofs apply with arbitrary live children and shared locks.
Reachability on the target side starts in the **switched source
context**. The argument does not produce a path from the initial
target to that context. Infinite branching alone is insufficient
to infer failure.

## Counterexample with a shared lock

Import [Relay.Thms](../../../Silmaril/SSA/LocalDivergence/Relay/Thms.lean).
The declarations in this section have prefix `SSA.LocalDivergence.Relay`.

The closed theorem **`counterexample`** refutes the forward divergence
part of pool uniformity. In the square for a single round, the source
runs on an entry and projects its feedback result. The target runs on
the projected entry. Both sides have the same four observations for
every supported entry satisfying the invariant and every named,
fitting observer. Iteration feeds the **unprojected** result back into
the source. Its extra name lets it link the next worker to the last.

| Declaration | What it checks |
| --- | --- |
| `localAct`, `unif` | Every action satisfies the full `Machine.LocalAct`, including `move`. Both rounds satisfy `Pool.UnifHyp`. |
| `named_unif`, `supports_J`, `supports_J'`, `initial_named` | The comparison hypotheses also hold for `Machine.namesPost` on both parameter-supported invariants. |
| `drops_name` | `Pool.KeepsNames` fails. The parameters, projected tag and parent's part need not support the previous worker's key. |
| `round_equiv`, `reverse_loop` | Full two-way order for the projected rounds and reverse order for the loops. |
| `source_growth`, `source_div` | One infinite sequence of boundaries joined by nonempty pool-only runs. After `n ≥ 1` rounds there are at least `n + 1` live threads, the channel is free and the parent is at level `n`. |
| `target_not_divAt`, `not_forward_loop` | No target schedule diverges beside the same silent observer from the specified initial channel. Consequently forward loop order fails. |

### How the name changes the infinite run

The [program](../../../Silmaril/SSA/LocalDivergence/Relay/Program/Defs.lean)
stores a level, the first worker's credential id and the newest worker's
private key. Projection keeps the first two fields. The parent forks
once per round, giving away half of its remaining channel share.
Exiting round `i` requires a certificate at level `i` from the first worker.

Each worker owns a credential. A finite capacity `k` permits any key
at levels below `k`. A linked credential permits every level for just
one key. The source can choose either kind. The target can choose
every finite capacity. The [pick instruction](../../../Silmaril/SSA/LocalDivergence/Relay/Machine/Thms.lean)
returns a fresh key and a natural number. `pick_infinite` checks that
distinct numbers remain distinct nominal outcomes.

The [lock formulas](../../../Silmaril/SSA/LocalDivergence/Relay/Sem/Defs.lean)
enforce the level test. Issuing a certificate temporarily deposits half
of the credential in a fresh lock. The worker acquires that lock to
recover the share and sends the whole held certificate cell along with
the message. Table agreement thus authenticates a certificate even if
the observer supplies the message.

On the [source schedule](../../../Silmaril/Proofs/SSA/LocalDivergence/Relay/Positive.lean),
successors announce their credential ids **before** their predecessors
disclose their keys. The parent already knows the right key when it
creates each link. The newest worker issues level zero. Each older
worker takes level `j` from its successor and issues level `j + 1`.
The parent can advance and all workers survive.

On the [target](../../../Silmaril/Proofs/SSA/LocalDivergence/Relay/Negative.lean),
the first credential bounds the parent's progress. Its id is reserved,
so allocating another credential there cannot remove the bound. Each
worker has its own finite bound. The proof orders the remaining parent
budget and the sum of worker budgets lexicographically. Fork can
increase the second while decreasing the first. It also rules out
bottom threads. Blocking is possible. No fairness assumption is used.

### Why an observer cannot distinguish the projected rounds

The single projected round has at most one worker. The parent returns
only the tag. Until the worker reads its successor's id, the fresh key
is absent from the table, every part, the outbox and the observer.
The active trees may already mention it. [`Hidden`](../../../Silmaril/SSA/LocalDivergence/Relay/Hidden/Thms.lean)
checks secrecy even across arbitrary moves by a named observer.

At the read, no credential at the announced id can be linked to
the hidden key. The finite table bounds any existing certificates
for this id and key. Freshness prevents creating a new credential
at that id after disclosure. [`Guard.worker`](../../../Silmaril/SSA/LocalDivergence/Relay/Challenge/Thms.lean)
records the bound once. All later replies fit a capacity one larger
than the bound. If the read never happens, capacity one suffices.

[`Snapshot`](../../../Silmaril/SSA/LocalDivergence/Relay/Snapshot/Thms.lean)
chooses **one capacity per observed run**. It covers the finite prefix
and diverging suffix together, and also runs with infinitely many
marked moves. The [round proof](../../../Silmaril/Proofs/SSA/LocalDivergence/Relay/Round/Order.lean)
replays thread steps and moves with the same observer states and marks.
Custody of the credential allows replacing its formula in private
resources. An empty final pool is impossible because the worker never
returns. In reverse, the source can choose the very same finite capacity.

The protocol and counterexample are new. The source question is
`notes/concurrent/equations.md` §4.6 (`fix-unif`) and
`notes/concurrent/proofs-pools.md` (P4). The construction uses
Krishnaswami's pinned calculus, including `lean/SSA/Thread/PoolEnv.lean`,
`PoolSafe.lean` and `lean/SSA/Par/Acts.lean`. The
[comparison guide](ssa-pool-comparison.md#source-correspondence)
credits the later formulation of `UnifHyp`, the retained-name law
and the reverse theorem to Krishnaswami and records the source credits
to Claude Fable 5.2. The result here is at the pool-tree level. It
does not claim a typed label encoding, fairness, or a failure under
name retention or finite nominal branching.

## Directly typed standard labels

**When does a pure map that discards names preserve autonomous divergence?**
In the standard calculus it suffices to derive the projected round
equation with the inner rules. With only a semantic pool equation,
it suffices to check the inhale annotations in the two bodies and
the common exit. Labels without inhale always pass. **Direct typing
alone does not imply finite branching.**

Import [Standard.Thms](../../../Silmaril/SSA/LocalDivergence/Standard/Thms.lean).
The namespace is `SSA.LocalDivergence.Standard`. The signature is
`Std.sig`, the typed thread machine is `(Std.model A).Mt` and lock
formulas have interpretation `(Std.thr A).sem`. Names have decidable
equality and form an infinite type `A`. No instruction is added.

Use `Ref.CDer (Std.specs A) (Std.eff A) (Std.ax A)` with partial
label judgments. The arguments of `.lab .part` are the stoup
refinement, the term and the input refinement.

| Stoup | Term | Input | Purpose |
| --- | --- | --- | --- |
| `L` | `s` | `K` | Common exit continuation |
| `.prod K M` | `t` | `M` | Source round |
| `.prod K M'` | `t'` | `M'` | Target round |
| `M'` | `h` | `M` | Projection, with `CTm.Pure h` |

In the square, the source runs `t` then applies `h` to right returns
only. The target runs `h` then `t'`. The feedback terms are
`CTm.fix s t` and `h.ssubst (.fix s t')`. There are two results.

| Evidence for the square | Other condition | Conclusion |
| --- | --- | --- |
| `CEqLab (Std.poolEq A)` at input `M` and stoup `.prod K M'` | `FiniteGhosts` of `s`, `t`, `t'` | `typed_fix_divAt` gives both directions of `Pool.DivAt`. `fix_divAt` takes semantic `CValidLab` proofs instead of derivations. |
| `CDer … (.eqLab false …)` at the same refinements | None on ghost branching | `derived_fix` gives `CEqLab (Std.poolEq A)` of the feedback terms, including both infinite observations. |

In the first row fix any parameter valuation `γ`, exit `e` and
logical part `p ∈ M.at γ e`. The known set contains the supports of
`γ` and `e`. Use any `Pool.Start` with that set and owned part `p.1`
and a fitting single-thread pool. The table, optional token, id,
named environment and its two states agree on the two sides. The
prefix may have arbitrary moves. At the specified final state the
pool diverges without further moves, including the case of reaching
bottom. There is no fairness, retention or depth condition. This
row makes no claim of transfer for infinitely many marked moves.

### Why the two proofs differ

* `heap_finite` covers read, write, allocation, free and binary
  choice. `thread_finite_iff` includes the typed ghosts. Exhale
  and observe must be determinate to step and `new` has one nominal
  outcome. For inhale, the **pair** of reply and enlarged heap
  matters. `FiniteGhosts` checks the set of nominal outcomes of each
  inhale at every valuation and heap. `inhale_finite` and
  `inhale_emp_finite` give sufficient tests. `of_noInhale` covers
  `RefinedConcurrent.NoInhale`.
* `label` and `region` check all continuations including those of
  forked children. `transfer` tracks these trees through the source
  prefix, the switch of the original id and the reached target.
  Observer moves leave the active trees alone. The [reachable
  obstruction](#a-reachable-obstruction-without-any-finiteness-assumption)
  now contradicts finiteness at the scheduled instruction. For
  `fix_divAt`, move `s` inside the left exit of each round by
  `Tree.dagger_bind`. This commutes with mapping the right exit.
  The reverse direction uses `Pool.Le.unif'`.
* An inner derivation of the square gives equality at the thread
  type. Krishnaswami proved uniformity for that equality. Precision
  of standard lock formulas transports the result back to the pin.
  [P7](../../../Silmaril/SSA/PoolBisim/Thms.lean) gives all pool
  observations. This use of the inner flag `false` is specific to
  the equation. `valid` accepts ordinary pinned label typings.
  Neither result assumes that all equations with flag `true`
  are sound at pool equality.

### An infinite choice the typing rules allow

`arbitraryValue_typed` derives the closed label
`λ_. let x = inhale (x : Val. emp) in k(x)`. From the empty heap
every numeral is a possible reply with no fresh names. The
successors return different numerals. A permutation fixing the
single known thread id fixes each successor. Thus
`arbitraryValue_not_finiteGhosts`, `arbitraryValue_choices` and
`not_finiteBranching` rule out both automatic discharge of the
annotation test and a global orbit bound for this result type.

This label returns immediately after one step. It gives no
divergence separation. The [relay](#counterexample-with-a-shared-lock)
uses a different signature and lock formulas. The case of a
**semantic pool square with arbitrary inhale** and no inner
derivation or name retention remains open in the standard calculus.

**Source.** Neel Krishnaswami, *ssa-v2*, `notes/concurrent/equations.md`
§4.6 and `model.md` §§5.2, 5.10–5.12. The declarations about standard
labels above are new. The pinned foundations include
`lean/SSA/Std/{Sig,Specs,EqPool,EqTEqEff}.lean`, `Ghost/Triples.lean`,
`Conc/{Term,Rules}.lean` and `Tree/DaggerLaws.lean`. The induction
adapts `Ref/Par.lean`. The invariant proof adapts the [later pool
comparison](ssa-pool-comparison.md#source-correspondence), including
its credit to Claude Fable 5.2. Purity and the [typed uniformity
proof](ssa-krishnaswami-revised.md) come from Krishnaswami's later
`Conc/{TermPure,EqUnif,EqTEqUnif}.lean`. The typings, semantic square
and conclusions here use the pinned judgments.

### Run the label examples

Build with `lake build --wfail +Silmaril.SSA.LocalDivergence.Standard.Thms`.
Save each block as its own file and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean`.
Changing the reply type from binary choice to the standard heap value
changes the finiteness test even when both assertions are `emp`.

```lean
import Silmaril.SSA.LocalDivergence.Standard.Thms

open SSA SSA.Nom SSA.Ref SSA.Std SSA.LocalDivergence.Standard

variable (A : Type) [DecidableEq A] [Infinite A]

def bit : sig.Ty := .sum .unit .unit

noncomputable def chooseBit : CTm (thr A) [] (.arr bit) (.lab (.arr .unit)) :=
  .lam (.inhale bit .emp (.app .stoup (.var .z)))

example : FiniteGhosts (chooseBit A) := by
  let : Finite ((model A).ty bit) := inferInstanceAs (Finite (Unit ⊕ Unit))
  exact ⟨fun γ w => inhale_emp_finite (B := bit) γ w, trivial⟩

example : ¬ FiniteGhosts (arbitraryValue A) := arbitraryValue_not_finiteGhosts

#print axioms SSA.LocalDivergence.Standard.typed_fix_divAt
#print axioms SSA.LocalDivergence.Standard.derived_fix
#print axioms SSA.LocalDivergence.Standard.arbitraryValue_typed
#print axioms SSA.LocalDivergence.Standard.not_finiteBranching
```

<details>
<summary>Worked example with a fresh location on every round</summary>

The source feeds back the fresh location. The target runs the
same instruction and feeds back unit. The client derives their
typings, proves the square and checks that the map fails
`KeepsNames`. Then it applies the divergence theorem.

```lean
import Silmaril.SSA.LocalDivergence.Standard.Thms

namespace Fresh
open SSA SSA.Ref SSA.Std SSA.Nom SSA.Pool SSA.LocalDivergence.Standard
open scoped ProdAlg
noncomputable section
variable (A : Type) [DecidableEq A] [Infinite A]

abbrev U : sig.LTy := .arr .unit
abbrev P : sig.LTy := .arr (.base SBase.loc)

abbrev K : LTyR (thr A).parts [] U := .arr .unit .top Fx.none
abbrev M : LTyR (thr A).parts [] P := LTyR.arr (I := (thr A).parts) (.base SBase.loc) .top Fx.none
abbrev drop : CTm (thr A) [] U (.lab P) := .lam (.app .stoup .unit)
abbrev left : CTm (thr A) [] (.prod U P) (.lab P) :=
  .lam (.new (.app (.snd .stoup) (.var .z)))
abbrev right : CTm (thr A) [] (.prod U U) (.lab U) :=
  .lam (.new (.app (.snd .stoup) .unit))

theorem typedDrop : CDer (specs A) (eff A) (ax A) (.lab .part (K A) (drop A) (M A)) := by
  apply CDer.lam .part (𝓔 := eff A) (ε := Fx.none)
  exact CDer.conseq .part (CDer.app .part (CDer.stoup .part) .unit (Fx.le_refl _))
    (fun _ _ _ => trivial)

theorem typedLeft : CDer (specs A) (eff A) (ax A)
    (.lab .part (.prod (K A) (M A)) (left A) (M A)) := by
  apply CDer.lam .part (𝓔 := eff A) (ε := Fx.none)
  refine CDer.subEffectReg .part (𝓔 := eff A) (ε := Fx.detNb.both Fx.none) ?_ (Fx.le_none _)
  apply CDer.new .part (𝓔 := eff A) (ε := Fx.none)
  exact CDer.conseq .part (CDer.app .part (CDer.snd .part (CDer.stoup .part)) (.var .z)
    (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem typedRight : CDer (specs A) (eff A) (ax A)
    (.lab .part (.prod (K A) (K A)) (right A) (K A)) := by
  apply CDer.lam .part (𝓔 := eff A) (ε := Fx.none)
  refine CDer.subEffectReg .part (𝓔 := eff A) (ε := Fx.detNb.both Fx.none) ?_ (Fx.le_none _)
  apply CDer.new .part (𝓔 := eff A) (ε := Fx.none)
  exact CDer.conseq .part (CDer.app .part (CDer.snd .part (CDer.stoup .part)) .unit
    (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem square : CEqLab (poolEq A) (.prod (K A) (K A))
    ((left A).ssubst (.pair (.fst .stoup) ((drop A).ssubst (.snd .stoup))))
    ((drop A).ssubst (right A)) (M A) := by
  intro γ x p hp D hd hr
  have hv := CValidLab.slet equivariant Heap.w1 (valid (typedRight A)) (valid (typedDrop A))
  have he := CEqLab.refl (E := poolEq A) equivariant Heap.w1 hv γ x p hp D hd hr
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  change RelAt _ _ _ _ (Tree.bind _ _) (Tree.bind _ _) _ at he
  have hb : (drop A).den γ x = Tree.ret () := by simp [CTm.den, Model.val]
  rw [hb, Tree.ret_bind] at he ⊢
  convert he using 1
  simp only [CTm.den, Tree.bind_assoc, Tree.ret_bind, Model.val, Model.var]
  congr 1

theorem forgets (a : A) : ¬ (drop A).KeepsNames (M A) := by
  intro keep
  have h := keep () a () (SepAlg.emp, Obs.none) trivial (by simp [CTm.den, Model.val])
  change supp (𝔸 := A) a ⊆ supp (𝔸 := A) () ∪ supp (𝔸 := A) () ∪
    supp (𝔸 := A) (SepAlg.emp : Part A (Heap A) (Fml A)) at h
  simp [supp_unit, supp_name, NomSepAlg.supp_emp] at h

theorem transfer (E : Pool.Env A (Heap A) (Fml A) ((model A).lab U)) [MulAction (FinPerm A) E.Q]
    (q q' : E.Q) (i a : A) (D : Finset A) (ha : a ∈ D)
    (hs : Start E D Tbl.nil i SepAlg.emp none q)
    (hf : Fits (thr A).sem (Cfg.one Tbl.nil i ((CTm.fix .stoup (left A)).den () a) SepAlg.emp none)
      (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D
      (Cfg.one Tbl.nil i ((CTm.fix .stoup (left A)).den () a) SepAlg.emp none) q q' ↔
    DivAt (model A).Mt (thr A).sem E D
      (Cfg.one Tbl.nil i (((drop A).ssubst (.fix .stoup (right A))).den () a) SepAlg.emp none) q q' := by
  have hD : supp (𝔸 := A) () ∪ supp (𝔸 := A) a ⊆ D := by
    simpa [supp_unit, supp_name] using ha
  exact typed_fix_divAt (p := (SepAlg.emp, Obs.none)) (.lam (.app .unit .stoup)) (.stoup .part)
    (typedLeft A) (typedRight A) (typedDrop A) (square A)
    trivial trivial trivial trivial hD hs hf

end
end Fresh
#print axioms Fresh.transfer
#print axioms Fresh.forgets
```

</details>

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.SSA.LocalDivergence.Relay.Thms +Silmaril.SSA.LocalDivergence.Critical.Thms +Silmaril.SSA.LocalDivergence.Standard.Thms'
git ls-files 'Silmaril/SSA/LocalDivergence/*.lean' 'Silmaril/Proofs/SSA/LocalDivergence/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

After importing `Critical.Thms` use `#print axioms SSA.LocalDivergence.divAt` and
`#print axioms SSA.LocalDivergence.transfer_divAt`. Also check
`#print axioms SSA.LocalDivergence.critical_of_separation` and
`#print axioms SSA.LocalDivergence.critical_choices`.

For the counterexample, run `lake env lean -DwarningAsError=true Example.lean`
with this public client.

```lean
import Silmaril.SSA.LocalDivergence.Relay.Thms

#print axioms SSA.LocalDivergence.Relay.counterexample
#print axioms SSA.LocalDivergence.Relay.named_unif
#print axioms SSA.LocalDivergence.Relay.source_growth
#print axioms SSA.LocalDivergence.Relay.not_forward_loop
```
