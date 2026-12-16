# Partial triples and deadlock at e62cbca4

[Neel Krishnaswami][credit], *ssa-v2*,
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
**Decision 67** in `lab-assertions-fork.md` §9 adopts validity on
runs (R) for partial triples. Thread-by-thread safety (S) stays a
sufficient proof method. The choice of meaning precedes the change
of calculus. At this revision [`LeS`][bridge] still requires S on both sides
and compares four observations. `ShowsStuckS` is separate.

## Which postconditions survive refinement?

[Invariant safety §§1, 4](refinement-a2ebf544.md#h1h4-on-the-released-domain)
labels the tests H1–H4. A run starts in any fitting table and named
environment at any reservation extending the given set D. D supports
the initial tree. At each reachable state require no local fault, only
the principal thread's results in the outbox, and the return post at
that state's known set. A principal stop must satisfy the stop post.
A stop can deposit a part that another thread later takes.

| Test | What the independent Silmaril proofs justify |
| --- | --- |
| H1 · What counts as a stop? | The written R checks a **past** stop at the **current** known set. [Outbox.Valid](outbox.md) checks the live node at every larger reservation. [`RunValidity.ValidRuns`][runs] uses the actual step and all its suffixes. For a fixed stop post, `fixed_stop_iff` identifies the two Silmaril predicates. |
| H2 · S implies R | Require monotonicity of both posts in known names. Without a restriction even immediate return fails for a post demanding the initial count of names. |
| H3 · Transfer from the upper program | On the released order use a fixed return post, or W1 and independence from private names outside D and the returned pair's support. Require a growing stop post. The lower program's S supplies fault freedom, exclusion of other results and the stop guarantee. |
| H4 · Standard N5 | With both fork annotations `l ↦ −`, actual runs preserve `l ↦ 0`. S demands that the exit accept **every** singleton value there. Changing both annotations to `l ↦ 0` repairs S at the same erased tree. |

For ordinary calculus exits, `PostL` is fixed. For general indexed
posts, monotonicity alone cannot give H3. See the
[private-name tests](refinement-a2ebf544.md#testing-a-knowledge-indexed-post).
The environment can take a value and part from the outbox without
learning the final private reservation.

## What the fifth observation changes

A dead state has no pool step or environment move and no thread at
bottom. To observe it as stuck, a thread must still be live. The
observation records **which environment state** was reached.

- **G1–G2.** `Sys.Sim.dead` reflects deadness. Moving a sibling into
  the environment hides that sibling's bottom flag. `dead_names`
  handles a change of reservation under W1 and equivariance when
  the new set knows the state.
  `dead_rel` compares equal roots. Halting the observer lets it test
  a live pool that has no step.
- **G3.** `LeS.replace_stuck` takes both the old comparison and
  `ShowsStuckS`. It assumes a known, good pool, compatible token,
  W1, persistence, equivariance and no invention of names. See also
  [replacement with a family of tests](observations.md).
- **G4 and N1.** Half-shares suffice to distinguish the two orders
  of acquisition. The rival holds the second lock and can take the
  first. Taking the first disables the rival at its *initial*
  endpoint. Waiting for the second need not disable the rival
  there. It can still lead to deadlock **after** the rival moves.
  The source test needs precise formulas and an empty part admitted
  at the first lock. At a single held lock, acquire/release can be
  stuck where return cannot. See the [standard open-pool tests][g4].

### Standard N5 with all five observations

In [Silmaril's independent proof][joint] the parent forks a child
that stops, joins it, reads the cell and discards the reply. Before
the join is enabled the child can step. After the join the read has
an outcome. Neither this pool nor immediate return can give the
stuck observation, even beside a moving environment.

By `order_iff`, the extra test is precisely the source `ShowsStuckS`.
By `n5`, all five observations agree in both directions. At every
N5 exit at least `|D| + 1` names are known. At an admissible start
immediate return can exit with just D. This refutes unrestricted
H3 and any characterization of those indexed return posts using
only observer coverage (V4). The post is equivariant and monotone.
Both comparisons already satisfy S for unrestricted results, so
relaxing *just* the domain to fault freedom preserves this example.

To extend other comparisons, use `order_of_base` if all actions in
the lower tree are base actions with I0 (they never offer zero
outcomes). `order_of_fork` handles an immediate join when the inline
tree has this property and is safe, children of the body do not
return, and the join formula admits some nonempty part. Use
`avoids_fork` if the forked program satisfies only the fault-free
domain condition. Safety of the inline program is still required.

### Other examples in invariant safety §1.3

- **[N6 and N7][n67].** In N6 every run taking the branch sees zero.
  The hypothetical nonzero case reads a freed cell. No S post works,
  so the released order cannot even compare this tree to itself.
  With all five observations, [`JointPosts.n6`][joint] proves both
  directions against return on the **fault-free** domain. The child
  can always stop while the join waits. The inlined read is safe at
  zero even though one of its continuations would fault.
  In N7 the child at bottom never supplies the join. Both programs
  agree with bottom on the four observations. Even singleton formulas
  leave S testing the unreachable numeral. Bottom counts as divergence.
- **N8.** The claimed result of the two locked increments is 2
  **on return**. The other claim concerns S with a *fixed invariant*
  and no auxiliary state. Destruction would have to accept the
  initial zero cell again. The phrase “at best” gives no S proof
  of an upper bound of 2. With the broad cell formula, destruction
  tests arbitrary values. Equality to a straight write and a total
  typing of N5 are explicitly guesses.

## From the decision to the rules

In `refinement.md` §§4.11–12, O0–O3 describe a change to the SC
pool order. O4 in `invariant-safety.md` §4 concerns the calculus.
These stages have different premises.

| Stage | Evidence and remaining test |
| --- | --- |
| O0 · Local faults | At the pin `ThrFault` and `LFault` supplement `Fault`. On a fitting pool the old fault implies the local one. At an action check every compatible frame and all outcomes fresh for the known names. [Silmaril’s trichotomy](localoutcomes.md) gives priority to a fault, which can coexist with a step. Off bottom and without faults, deadness means all threads wait and the observer cannot move. |
| O1 · Simulations | [Splitting on fault-free runs][domain] uses support and locality. Building a new valid pool still requires composition of whole units, including their children. Track allowed returns in resumption, synchronization and loop rounds. A finite unrolling must leave enough rounds to preserve the final heads. |
| O2 · Domain and adequacy | [The separate no-fault order][domain] requires both sides to be supported and free of reachable local faults. Replacement for the fifth test also requires the new whole pool to be fault-free. Below return or bottom the comparison reverses. For scheduler adequacy (P5) and the tree bridge (P7), account for empty action outcomes or assume I0. |
| O3 · Equations and effects | Test each surviving law and the predicates of units with the new domain and observation. G4 excludes the unrestricted lock laws. The whole-lock variant is a separate hand claim. Fork-first and fork-past keep totality of the local computation as a side condition. |
| O4 · Partial typing | [Annotated soundness and read-only invariance][runs] use existing rules. For a new subsumption rule prove the run laws for sequencing, frame, forgetting, loops and fork, and transfer the stop guarantee and effects. The proposed rule drops the lower typing premise and can change the exit assertion. |

**Why stops matter.** A token formula may accept more than the stop
post. No fault and acceptable returns alone can miss a detached stop
that deposits too much. [`Order.constant_iff_stops`][domain] reduces
transfer for a fixed return post to the lower stop condition.
`ExactTokens` is sufficient. This gap in a proof from fault freedom
alone does not refute transfer along a comparison. Total typing,
fair scheduling, RA adequacy from R alone and an order on atomic
programs are separate questions.

## Atomic programs and signatures

Use the [source imports and counter example][bridge] for this cut.
The counter starts at zero. A successful CAS moves a unit of resource
into the atomic location. In the new instance that unit is a fixed
cell `c ↦ 0`. The family accepts `emp` at zero, this cell at one
and nothing elsewhere. Two copies conflict. The closed theorem
excludes faults and gives a numeric reply on every exit. It gives
no exact reply or progress bound. The more general argument about
finite capacity of fractional units in §7.5 is by hand.

**TR2 (§5.3).** A signature map with bijective replies transports
thread trees, bind, iteration and erasure. Reflecting RA safety
along the map uses injectivity. Lifting step 1 into the atomic stage
uses empty owned atomic cells and two posts monotone in known names.
The reverse implication needs no such monotonicity.
`RValidReg.aSafe_inStage` requires the denotation to be the image
of a tree without ghost actions. A calculus tree can contain
`observe`. The proposed transport of *runs* via a machine with
ghost steps (R1–R4) has a different scope from the missing
`SafeRel.Observe` clause for mixed atomic and ghost programs.

## What changed in the source

Ten of the 45 notes change since [a2ebf544](refinement-a2ebf544.md).
The concurrent directory contains all but the decision record.

| Notes | Change |
| --- | --- |
| `refinement.md` §§4.9–12, `invariant-safety.md` §3.2, `../lab-assertions-fork.md` §9 | G1–G4 reach Lean. Local faults and the implementation plan for decision 67 follow. |
| `ra/cas.md` §§5.3, 7.5, 8–9, `ra/README.md` | Tree relabelling, the ghost signature, and a counter that takes a nonempty resource. |
| `signature-proposal.md` §1.7, `bridge.md`, `lean.md`, `safety.md`, `README.md` | B1 gives `Sig.Des`. B2 factors `Ref.Interpretation` out of the model and `ThrNames` out of the thread model. Transport along an equivalence uses `TransportMap`. The machine is still present in the effect algebra here. |

### Later source, outside this release

The following statements are in Krishnaswami's source by
`57b360fa2c02e410ce64d5da5aa4dea3c723d9a8`. The imports above
remain at `e62cbca4`.

- **H1–H2 and (T)** (`32d5232`, `cba28eb`).
  `SC.Pool.OkAt` tests the live stop node at the **current**
  reservation. This is a third formulation of R-s.
  `SafeD.validRuns` requires both posts to grow.
  The trichotomy includes bottom and makes no exclusivity claim
  for faults. Its action wait excludes a fresh representative.
  Silmaril's `fresh_outcome` explains why this is equivalent to
  offering an empty set when the action does not fault.
- **H3** (`c4ad7a2`). `LeS.validRuns` assumes W1 and a monotone
  stop post. For the return post, both indices must contain D,
  and the *destination* must contain the support of the result
  and part. Membership must transfer between any such indices.
  For a monotone return post, `independent_iff_transfer` below
  proves equivalence with Silmaril's two-sided support test.
  The lower tree is still S-safe.
- **TR2 on runs** (`57b360f`). `PRelab.outR_eq` uses bijective
  replies, injectivity and equality with the restricted machine.
  `machG` adds the ghost actions. `run_triple_stage`,
  `run_tripleTotal_stage` and their erasure variants apply to
  closed step-1 derivations under `Std.specs`, with the stated
  heap precondition, `CEffAlg.ActValid` (B2′) and both
  `Rl false` equality-effect rules excluded. The axiom table is
  a parameter. These are run theorems about the image of an old
  program. The safety interface for mixed code remains separate.

## Check the comparisons

Save as `Client.lean` and run from the repository root.

```sh
lake --wfail build +Silmaril.SSA.Refinement.JointPosts.Thms +Silmaril.SSA.Refinement.RunValidity.Runs
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.JointPosts.Thms
```

```lean
module
import Silmaril.SSA.Refinement.JointPosts.Thms
import Silmaril.SSA.Refinement.RunValidity.Runs

open SSA SSA.Nom SSA.Refinement Observations Outbox.N5

-- Start with a single known address. A post can demand two known names.
example (l : ℕ) :
    let M := (Std.modelD16 ℕ).Mt
    let Sp := fun _ : Finset ℕ => (∅ : Set (Resources ℕ))
    let p := part l (.num 0)
    let c := wide l
    let r : Code ℕ := Tree.ret .unit
    Pool.ShowsStuckS M Std.Fml.sem Sp {l} c r p ∧
      NoFault.EquivS M Std.Fml.sem Sp {l} r c p ∧
      RunValidity.ValidRuns M Std.Fml.sem (IndexedPosts.atLeast 2) Sp {l} c p ∧
      ¬ RunValidity.ValidRuns M Std.Fml.sem (IndexedPosts.atLeast 2) Sp {l} r p := by
  obtain ⟨h, k, _, yes, no⟩ := JointPosts.hidden_count (Finset.mem_singleton_self l)
  rw [Finset.card_singleton] at yes no
  exact ⟨(JointPosts.order_iff.mp k).2,
    ⟨NoFault.of_observations h, NoFault.of_observations k⟩,
    RunValidity.of_outbox yes, fun hv => no hv.returns⟩

-- N6 is equivalent to return only after changing the domain.
example (l : ℕ) :
    let M := (Std.modelD16 ℕ).Mt
    let c := NaturalOrder.N6.program l
    let p := part l (.num 0)
    NoFault.EquivS M Std.Fml.sem (fun _ => ∅) {l} c (Tree.ret .unit) p ∧
      ¬ Pool.LeSRev M Std.Fml.sem (fun _ => ∅) {l} c (Tree.ret .unit) p :=
  ⟨JointPosts.n6 (Finset.mem_singleton_self l), (NaturalOrder.N6.outside _).1⟩

-- A fixed assertion with a support check allows transfer.
example (D : Finset ℕ) (P : Set (PUnit.{1} × Resources ℕ)) :
    Outbox.Independent D (fun K => {z | z ∈ P ∧ supp z ⊆ K}) := by
  have mono : Monotone (fun K : Finset ℕ => {z | z ∈ P ∧ supp z ⊆ K}) :=
    fun _ _ h _ hz => ⟨hz.1, hz.2.trans h⟩
  apply (JointPosts.independent_iff_transfer mono).mpr
  exact fun _ _ _ _ _ h hz => ⟨hz.1, h⟩

#print axioms SSA.Refinement.JointPosts.hidden_count
#print axioms SSA.Refinement.JointPosts.n6
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[joint]: ../../../../Silmaril/SSA/Refinement/JointPosts/Thms.lean
[n67]: natural-order.md
[g4]: open-lock.md
[bridge]: ../krishnaswami-bridge.md
[runs]: run-validity.md
[domain]: no-fault.md
