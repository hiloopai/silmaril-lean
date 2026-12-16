# Changed statements and counterexamples

These are **Neel Krishnaswami’s** changes to *ssa-v2*. The comparisons in
[Silmaril](integration.md) are separate work. A counterexample to a
discarded model can be useful even when the corrected model validates
the desired rule. Keep the two statements and their observations distinct.

## At the pin

Use [sections.tsv](sections.tsv) to locate numbered corrections
and the [declaration index](declarations.tsv) to find the source modules.

| Source items | What a faithful statement must preserve |
| --- | --- |
| `proofs.md` §0.3, 1–5 | Pair-let associativity, explicit strength, two interpretations of an effectful instruction, semantic purity for uniformity and unit elimination for the empty-stoup involution. |
| Same, §11.3, 1–4 | Powers and copowers in the construction are identified up to isomorphism. Specify strength. Substitution for EEC† equations goes through β. Separate the proved structural lemmas from the standard facts still cited. |
| Same, §11.3, 5–7 | The source proves purity via a logical predicate, identifies indexed and ordinary Freyd structures and proves completeness for the two fragments. Older lists of open problems predate those proofs. |
| `ssa.md` §§2–5 | The source lexical calculus inherits λ_lab equality. Silmaril proves [reflection into the paper region rules](sequential.md#lexical) on iteration-free expressions with unrestricted block recursion. Keep permitted and used successors distinct, and retain the reorder premise in the comparison of strict nestings. |
| `lab-assertions-theory.md` §0.2, 1, 14 | Unrestricted inhale can select a freed name. Outcome agreement then fails under stoup substitution. Restrict accessible names and bind private ones. Check the consequences for havoc and the (W2) obstruction to fractional heaps. |
| Same, 2 | Separate witnesses at two preconditions need not give one witness at their disjunction. Express effects by behavioral predicates. |
| Same, 3, 7, 13 | Nondeterministic simulation can remove divergence. Retain the corrected determinism/nonblocking alternatives, a state-independent variant order, and the mode restriction on fix-β. |
| Same, 4–6 | Freeing memory changes room for havoc. Track freeing instructions. Require the exhale, observe and havoc side conditions on the equations themselves. Allow a frame for signature axioms. |
| Same, 8–10 | Check shape even at bottom. Keep (E6–E7), the strengthened effects and model requirements, the restriction on stoup substitution through read-only invariance, and generation in place of naïve inversion. |
| Same, 11–12 | Replacement uses nonblocking. Dead-store elimination requires the premise for arbitrary cell contents under the fixed frame. |
| `lab-assertions-par.md` §§6–11 | Single-frame agreement can fail beside other threads. A scheduler making only choices can diverge. A release/acquire read can change a view or have multiple replies. See [parallel and RA](assertions.md#parallel). |
| `lab-assertions-fork.md` §9 and `concurrent/equations.md` §§4.12–4.14 | Preserve the old semantics for its failed laws. Recheck the laws with run tokens, fresh ids, explicit release, totality where required and the revised effect predicates. See [thread laws](concurrent.md#thread-laws). |
| Base and concurrent (S4), (S8) | Active read-only invariance defeats stoup substitution even for standard reads. Even two total typings fail to lift loop-free equality under arbitrary valid threaded specifications. Standard threaded lifting omits pure uniformity. Standard sequential lifting includes it. See [base cases](assertions.md#refinement) and [threaded cases](concurrent.md#judgements). |
| `concurrent/theorems.md` §6.4, converse of (P6) | Open pool ends retain lock formulas erased by the closed scheduler. See the [refutations for three context grammars](concurrent.md#adequacy). |
| `concurrent/theorems.md` (S7), (P7), (L2), (L3), (T2–T4) | The pin contains forward product η even though the root omits it. Finite pool observations and bounded-depth comparisons have proofs. For the new unbounded proof and a refutation of the original law package, see [pools](concurrent.md#pools) and [thread laws](concurrent.md#thread-laws). |

## After the pin

The [first path list](delta.tsv) compares the pin with
`dc2923236a7349a66e9b3a9670d6590f23c112b5`, a later `master`
revision. There are 24 intervening commits including that tip.
Twelve Lean topics are new, 83 Lean files and six notes changed
and no path was removed. The 495-topic inventory, line references
and source-to-target mapping remain anchored at the pin. This section
traces the changes in order.

### Lock precision, effects and pool moves

The intermediate revision `f4d0142fc14b788b7cc31f27f23a5ffd5a797fcb`
is twelve commits after the reference revision on the same history.
The abbreviated commits below identify changes within this range.
Paths in the Lean column start at `lean/SSA/`. The [build audit](checks.md)
treats this revision separately. Neither the source indices nor the
target notice silently switch to these rules.

| Change | Lean evidence at this intermediate revision | Obligation when adopting it |
| --- | --- | --- |
| `3381576`, `4cd36aa`, `039539f` · (G5), release | `Thread/Parts.lean`, `Thread/PartsTot.lean`, `Thread/TEqRefl.lean`. Lock/held assertions and the release safety clause carry precision. The global `LocksPrecise` premise disappears. | Compare both definitions of safety first. Re-establish frame, transitivity, `Bisim.tEq`, `PiSafe.of_teq` and the standard instance under the revised clauses. |
| `43ece43`, `039539f` · (P5), (S7) | `Thread/PoolEnv.lean`, `Thread/PoolAdequacy.lean`. `SSA.Pool.ShowsFinS.exitsTo_closed` supplies the finite argument for `SSA.Pool.LeS.exitsTo_closed`. `lean/SSA.lean` imports the four previously omitted topics. | Preserve the exit theorem’s assumptions and all four topics. |
| `44ce9ef`, `c3aee88`, `d1d547f` · (F5), (F9), (S7) | `Conc/EffAlg.lean`, `Ref/Judge.lean`, `Conc/MetaEta.lean`. `SSA.Ref.CEffAlg.le_bot`, `SSA.Ref.SubD.bot`, `SSA.Ref.CDerOn.lab_of_isBot`, `SSA.Ref.CDerOn.arr_eta`. | Predicate downward closure is guarded off bottom. Effect comparison is needed at inhabited exits. Forward arrow η no longer needs an alternative at bottom. Retain the other rule restrictions. |
| `ac16bbd`, `de9de57`, `f4d0142` · (L2) | `Thread/PoolLawAhead.lean`, `Thread/PoolLawJoin.lean`, `Thread/PoolLawDetach.lean`, `Thread/PoolLawGoals.lean`. `SSA.Pool.EquivS.join_join`, `SSA.Pool.EquivS.detach_past`, `SSA.Ref.poolLaw_joinJoin` and six `SSA.Ref.poolLaw_detach…` theorems. | Audit move simulations and safety on both sides. Of the 15 fields, the additional proofs cover join–join and detach past join, detach, newlock, acquire, release and destroy. The five fields left by this list are `forkJoin`, `forkFork`, `detachFork`, `forkFirst` and `forkPast`. |

### Decisions in the notes

`24fd9de` and `cc7753d` revise `notes/lab-assertions-fork.md` §9
and `notes/concurrent/{syntax,equations,theorems}.md`. Check each
decision against the actual derivation family and its model instances.

- [ ] Decision 34. Keep nonblocking on the right of the determinism
  rule explicitly. The revised rule drops a thread-former premise.
  See the [determinism proofs and their restrictions](concurrent.md#laws)
  and [the failure of unrestricted effect transfer](concurrent.md#adequacy).
- [ ] Decisions 35–36. Check equality rules for meet and existential
  label types and the pure fix-uniformity rule. Distinguish (S8)
  for single axioms from conservativity for chains of equations.
- [ ] Decision 37. Validate (F4) on thread generators and (F10) on
  bounds for effects after removing a variable. The latter already
  has a Lean condition `CEffAlg.WkBound` and a standard instance.
- [ ] Decision 38 at `29b356ee33c1f1096d49be81886f9c53d332a336`
  strengthens (F6). Effect order depends on the assertion only through
  the environments with a satisfying state. This commit changes only
  notes. Check the general interface against `SSA.Std.eff_leEnv`.
  The proposed general law representing every set of predicates by an
  effect is rejected. Reverse arrow η needs representation of the
  predicates of the particular label.
- [x] Decision 39 at `2b00f6677a6ba520683bc5420da388edf402de4a`
  defers (S12) until ghost operations are atomic and noninterfering.
  For the restricted executable language see the [closed erasure
  theorems](#fork-preconditions-and-choice).

### Uniformity and the converse at a token-free part

Revision `d1494333cdbf1412c581fc17c0801ef1df2bce21` incorporates
two further results. The numbering is local to `notes/concurrent/`.

- [x] (G5) `2afbb80`, `e778664`. In `lean/SSA/Thread/TEqUnif.lean`,
  `SSA.Machine.TEq.unif` requires safety at both invariants and
  checks the simulation premise on entries of the first. Retain
  support, monotonicity, no invention, equivariance and (W1).
  `TEq.dagger` uses the identity map. The note distinguishes
  closure of typed thread equality from closure of pool equality
  and from an inference rule for pure label terms. For pools,
  see the [subsequent proofs and counterexample](#pool-uniformity).
- [x] (P9b) `6e1b5fa`. `SSA.Pool.Equiv.agreeNom` gives the
  converse at a token-free part. `SSA.Pool.equiv_thrF_iff` requires
  safety of both embedded trees as well as support and the model
  hypotheses. Include `lean/SSA/Thread/PoolUnbridgeOrder.lean`
  explicitly. This topic and its dependencies `PoolUnbridgeRun`
  and `PoolUnbridge` are outside the import root at this revision.

### New rules and detach past fork

Revision `eecd29cc429be8559cd029a8b8d588ac55e7327a` includes
`afa2145` and adds one more (L2) proof.

- [ ] In `lean/SSA/Conc/Rules.lean` the derivation constructors
  `SSA.Ref.CDer.det`, `eqMeet`, `eqExLab` and `fixUnif`
  implement decisions 32 and 34–36. Inspect `Conc/TermPure.lean`,
  `Conc/EqUnif.lean` and `Conc/EqTEqUnif.lean`. Use
  `SSA.Ref.EqSem.ofTEq_unif` for the typed thread interpretation.
  Check `EqSem.DetSound` and `EqSem.Unif` when switching to another
  interpretation. Declaring these properties alone proves no law.
- [x] `lean/SSA/Thread/PoolLawDetachFork.lean` and
  `Thread/PoolLawGoals.lean` give `SSA.Pool.EquivS.detach_fork`
  and `SSA.Ref.poolLaw_detachFork`. This brings the list to **11
  of 15**. `forkJoin`, `forkFork`, `forkFirst` and `forkPast`
  remain outside these results.

### Notes and imports through dc29232

The topics in `lean/SSA/` are identical to those at `eecd29c`.
`lean/SSA.lean` adds explicit imports of `Conc.TermPure`,
`Conc.EqUnif` and `Conc.EqTEqUnif`. The three (P9b) files above
still require the extra import. `SSA.Std.detSound_teqEq` and
`SSA.Std.unif_teqEq` supply the new conditions in the standard
inner interpretation. The properties of pool equality under these
rules remain separate. Under decision 39, the proposed ghost
redesign would retain choice and fresh names, keep allocation and
free as real code, and avoid surrendering resources. The source
has yet to implement that design.

The [Silmaril adaptations to the pin](../guides/ssa-krishnaswami-extensions.md)
use the original release and subtyping rules. They include the (P9b)
converse, the eight subsequent (L2) proofs and uniformity for typed
thread equality. In this interpretation the generic detach–release law
and the general uniformity theorem require an extra precision premise.

### Using the revised judgments

Import [KrishnaswamiRevised](../guides/ssa-krishnaswami-revised.md)
to use Krishnaswami’s changed safety and subtyping rules through
`dc29232`. These rules coexist with the pin. Silmaril added the
following comparisons in `Compatibility`.

- [x] `SafeDRev.toPinned`, `SafeDTORev.toPinned` and
  `TEqRev.toPinned` transfer partial safety, ordinal-indexed safety
  and thread equality. Precise formulas suffice for the converse.
  `releaseThenStop_separates_safety` and
  `releaseThenStop_separates_tEq` refute unrestricted converses.
  The revised `TEqRev.unif` needs no global lock precision.
- [x] `SubDRev.iff_subRev` characterizes the revised label rules
  given semantic entailment. `SubD.incomplete_zero` refutes
  completeness of the original rules at an empty argument type.
  `Der.toRevised` and `DerS.toRevised` retain the base and
  spawning judgments.
- [x] The [revised umbrella](../../../Silmaril/SSA/KrishnaswamiRevised/Thms.lean)
  includes the later concurrent judgments with `eqMeet`,
  `eqExLab`, `det` and `fixUnif`. Krishnaswami’s
  `Std.CEqRev.sound_std_teq` covers all their rules for the
  standard inner interpretation. For pool equality,
  `Std.CEqRev.sound_std_inner_noEqEffect` uses
  `CRuleRev.NoDet`. This also excludes `det` and `fixUnif`.
  The stronger assumptions of the later general effect
  interfaces below require a separate comparison.

## Beyond dc29232

The [second path list](delta-later.tsv) compares `dc29232` to
`6f25f340b3c1d0be3af24c1bc85b0decbb29d8c0`. This is a further
ten commits. Four Lean topics were added, eleven Lean files and
five notes modified. Some modifications affect the same paths as
the first list. The net difference **from the original pin** is
16 new topics, 87 modified Lean files and six modified notes, with
no deletions. These later changes are independent of the reference inventory.

| Claim | Evidence at this revision | Consequence |
| --- | --- | --- |
| (P9), (T4) | `lean/SSA/Thread/PoolUnbridgeNode.lean`, `Conc/EqPoolNoEff.lean`, `Std/EqPoolNoEff.lean`. `SSA.Pool.EquivS.not_cut`, `SSA.Std.not_keepsEffAt_poolEq`, `SSA.Std.not_keepsEff_poolEq`. | **Negative** Extending the converse to arbitrary thread nodes fails. Newlock followed by destroy separates read-only and determinism, and acquire followed by release separates nonblocking. An argument requiring the general `KeepsEff` premise for standard pool equality cannot be completed in this model. Compare the typed-thread interpretation separately. |
| (F4), (F6), (F10) | `lean/SSA/Conc/EffAlg.lean`, `Std/Eff.lean`. Thread generator congruences, `le_env`, `wk_bound`. | Decisions 37–38 become interface laws. Recheck the standard instance and the assumptions of all the affected syntactic results. |
| Uniformity | `lean/SSA/Thread/PoolUnif.lean`, `SSA.Pool.showsFin_unif_equiv`. | Given `UnifHyp` and pool equivalence of the transported bodies at the first invariant, finite observations match both ways. (P7) starts from the stronger typed thread equality. |
| (L2) fork–join | `notes/concurrent/equations.md` §4.12 and `proofs-laws.md`. | The body must not stop its own thread. Children it forks must not return. Check the region interpretation and the scope of the proposed general tree law separately. |
| (S12), decisions 39–40 | `notes/lab-assertions-fork.md` §9. | The later design drops `new` with inhale, distinguishes real, ghost and specification code, and proposes distinct computational and ghost variables. Both may occur in assertions. Only computational variables may occur in computations. Erasure remains a design and proof obligation. |

The Lean topics are identical to revision
`f28b28f2346deebf0906de388dd946181c52a194`. At
`169a50f2d36041aa5de88233a89cf52c9e12ed0c` the root imports
the converse and its counterexamples. At `6f25f34` it also
imports `SSA.Thread.PoolUnif`. For infinite pool observations,
the note singles out the direction from the original loop to the
loop on the mapped states when the map can drop a name. A restarted
environment may lack that name. Keep this problem separate from
both the finite theorem and [Silmaril’s unbounded proof of (P7)](../guides/ssa-pool-bisim.md).
See [the later proof with a name condition](#pool-uniformity).

## Preconditions and typing

The [third path list](delta-typing.tsv) runs from `6f25f34` to
`2a270df09a4198d494481f6c0ecb2a50b605ac03`, observed on
2026-12-16. The net change from the pin spans 54 commits and
141 paths. Krishnaswami added 26 Lean topics and one note and changed
107 Lean files and seven notes. No path was deleted. The changes
to (S7) come in stages.

- **Decision 41** at `d624248a5142e21987e03fb44a89210b6b9cb60c`.
  In `notes/concurrent/{syntax,equations,theorems}.md` and
  `notes/lab-assertions-fork.md` the side conditions of exhale,
  observe, fork and newlock apply at environments where some state
  satisfies the precondition. For example, exhale requires
  determinacy there. Fork and newlock require precision there.
  The old typing counterexamples rely on global side conditions.
  Recheck substitution, rewriting under the precondition, reverse
  product η and both directions of sum η on the new rules.
- **Decision 42** at `5728aa744fb48b4b2819c589ea9debe88ba550fe`.
  In `notes/concurrent/{syntax,theorems,lean}.md` and
  `notes/lab-assertions-fork.md` the effect algebra drops (F9)
  and restores unguarded (F5). A label with an impossible
  precondition is still above every label of the same shape.
  `SubD.bot` is a subtyping rule in its own right. Recheck
  arrow η without universal effect comparison at bottom.

Both decision commits change notes only. At `5728aa7` the implementation
still has the global side conditions and the `CEffAlg.le_bot`
and guarded `pred_le` fields in `lean/SSA/Conc/EffAlg.lean`.
`a07cd4110376371e62c806eceb828d0da7123a3c` implements decision
42, including the revised proof of `SSA.Ref.CDerOn.arr_eta`.
`7c4f71df7d2d37d87299cfa0ef091612b0c9bbfd` implements
decision 41. `SSA.Ref.CDerOn.newlock_precise` now has a
precondition-dependent conclusion. The Lean tree is unchanged
at `87442f40a7048075efcd17119ceab49afbf1da04`.

- [x] **Negative** At `87442f4` Krishnaswami identifies a
  child precondition that omits a fact known to the parent.
  Silmaril’s [`fork_separates`](../guides/ssa-refined-concurrent.md)
  distinguishes decisions 41 and 43 in the standard model.
  Without sharing, replacing a constant by an equal variable
  destroys every child typing despite effect transfer.
- [x] **Decision 43** at `d71a08891a09ff474960431bd13f169013d84ae1`.
  The child may assume a pure assertion entailed by the full parent
  precondition. Its transferred resources are unchanged. For the
  semantic rule the proposed assertion says that some state
  satisfies the parent precondition at this environment. The
  [companion typing proofs](#rewriting-under-the-precondition)
  derive the rule and identify the restrictions. At `2a270df` this change
  is in `notes/concurrent/syntax.md`. The `fork` and
  `forkTotal` rules in `lean/SSA/Conc/Rules.lean` still give
  the child only its original annotated precondition.
  See [the subsequent implementation](#fork-preconditions-and-choice).

### First segments of a revised pool

For Krishnaswami’s independent approach to (P7) on the revised
calculus, `3d176ca` adds `lean/SSA/Thread/PoolSloppy.lean` and
`ad3f0d0` adds `lean/SSA/Thread/PoolSloppyBeside.lean`.
`SSA.Sys.mark_inf_cases`, `SSA.Pool.GInv.move` and
`SSA.Pool.Env.Named.sloppy` cover marked infinite runs, an
invariant for exchanges and placing the pool beside an environment.
`98ff9d0` accounts for moves charged to the budget and
`daadfb9` adds `SSA.Pool.split_until` in
`lean/SSA/Thread/PoolSloppySplit.lean`. At `87442f4`
all three topics lie **outside the root**. At `d2467f2` add
`lean/SSA/Thread/PoolSloppyMerge.lean` to reach all four.
`SSA.Pool.merge_sloppy` simulates the marked first segment in
the pool with exchanges, assuming (W1), persistence and no
invention. At `a0e82b4`, `SSA.Machine.TEqF.pool_div_seg`
and `pool_inf_seg` handle runs remaining in the first segment.
`0e58797` factors out the nominal option instance into
`lean/SSA/Nom/Option.lean`. From `3c636e9` the four topics
on exchanges are explicit root imports. Runs traversing
arbitrarily many segments remain a separate case in this
source proof. See the [Silmaril bridge for the pin](concurrent.md#pools).

## Restricted fork and join

At `d313f96b7fd926454ca15d676f23000fc438d9ce` Krishnaswami
changes the (L2) field in `lean/SSA/Conc/EqPoolGoals.lean`
and proves the changed statement. The [counterexample to the
pinned field](concurrent.md#thread-laws) still applies to the pin.

| Source topic under `lean/SSA/` | New result and scope |
| --- | --- |
| `Thread/ChildStops.lean` | `SSA.Tree.ChildStops c` forbids a return leaf below **any** edge into a fork child. By `SSA.Tree.NoRet.bind_eq`, substituting a continuation cannot change such a subtree. This does not require termination. |
| `Thread/PoolAheadSim.lean`, `Thread/PoolForkJoin.lean`, `Thread/PoolLawForkJoin.lean` | `SSA.Pool.EquivS.fork_join` combines the two simulations under child non-return, safety, equivariance and (W1). |
| `Thread/PoolLawGoals.lean`, `Conc/ChildStops.lean` | `SSA.Ref.poolLaw_forkJoin` supplies the restricted field. `SSA.Ref.CTm.den_stops` covers regions and labels. `SSA.Ref.sat_ofPool` uses `SSA.Ref.CTm.den_childStops` for the region in the law. |

The empty stop postcondition in `PoolEqT` already constrains
the main thread on safe inputs. The new tree hypothesis addresses
returns in *nested* children. Check both when adapting this proof
to a term-level interface in Silmaril. At `24b5622` the
root lists the new topics explicitly. At `53ef5e9` the
intermediate configuration is generalized to `SSA.Pool.FJThr`,
for an arbitrary triple of trees.

## Proposed ghost calculus

`notes/concurrent/ghost.md` first appears at `7c2ae0a`. These
line numbers apply there only. The unchecked alternatives in this
section are **research proposals**. For the operational proofs about
the retained design see [executable terms](#fork-preconditions-and-choice). See [decision 44](#decision-44)
and [decision 45](#fork-preconditions-and-choice) for later designs.
Krishnaswami proposes replacing
several rules. At `2a270df` he records a provisional choice of
havoc without a binder. Keep the original judgments and
counterexamples available when evaluating the proposal.

- [ ] Lines 1–44. Distinguish real actions, ghost observations
  and specification code. State atomicity and which steps
  preserve every frame.
- [ ] Lines 45–72. Separate computational and ghost variables.
  Restrict the free variables of code. Give both substitutions
  and track the binders of formulas and thread annotations.
- [ ] Lines 73–132. Type functional observation, atomic havoc
  of a precise part and binary choice (`flip`). A replacement
  by havoc must fit every frame the old part accepted. Prove
  nonblocking and check name restrictions. Specify all effect
  predicates, including `exec`. Choice is excluded from
  read-only code because duplicating it can change the result.
- [ ] Lines 133–166. Recheck laws after removing inhale, exhale
  and ghost name creation. Keep allocation and free as real
  actions. Prove or refute exact havoc and havoc before a write
  beside other threads, the choice laws and the derived order.
- [ ] Lines 167–178. **Open** (S12) Give the exact observation
  relation for projecting away ghost steps and tokens. Show
  that erasure removes ghost variables and annotations for
  executable terms, retaining computational thread operations.
- [ ] Lines 179–219. **Open** Fix the status of general atomic
  replacement, choice as a generator, admissible havoc names
  and the use of decision 41. The note ends with implementation
  order and references.

### Atomic update

In `notes/concurrent/ghost.md`, `129ed82` provisionally treats
`flip` as a term former. At `98de6b6` Krishnaswami generalizes
havoc to atomic `update` with a ghost result. The earlier choice
of binder-free havoc is now a special case. Line references below
are at `a71b579`.

- [ ] Lines 73–138. Type replacement of a precise part by a
  nonempty family of parts with the same footprint. Show
  compatibility with all frames in both directions, preservation
  of scheduler tokens, equivariance and nonblocking. Check
  information flow from the result binder.
- [ ] Lines 139–175. Validate the update laws and associativity
  of choice. Compare the original inhale/exhale, including its
  observable intermediate gap, to the single atomic action.
- [ ] Lines 176–213. **Open** State and prove the precise
  invisibility claim beside an arbitrary environment. Contents
  can become visible when handed off. Check deterministic
  same-footprint fix simulation and operational erasure separately.
  Changing which frames fit falls outside the proposed condition.
- [ ] Lines 214 onward. Track the remaining choices and distinguish
  them from judgments already defined in Lean.

### Decision 44

At `98dd29c` Krishnaswami defers havoc and atomic replacement.
The earlier update obligations remain questions for a future
relational calculus. For the reduced proposal in
`notes/concurrent/ghost.md`, compare these historical requirements
with the [retained design](#fork-preconditions-and-choice).

- [ ] Lines 31–118. Give computations and assertions the correct
  access to each variable class. Prove functionality of
  `observe` at the precondition and check all five predicates
  on `observe` and `flip`. Both operations must be nonblocking.
  Choice can change outcomes and is specification code.
- [ ] Lines 119–159. Check the proposed choice laws, derived
  order and determinism rule. Retain real allocation and free.
  Decision 45 supersedes the choice of a term former.
- [ ] Lines 160–171. **Comparison** (S12) Relate runs after erasing
  observations, annotations and tokens for a term with the
  `exec` effect. Account for retained forks, locks and infinite
  executions. Define the observation relation explicitly.
- [ ] Lines 172 onward. **Deferred** Relational replacement,
  fix simulation and equality up to an assertion beside threads.

## Pool uniformity

The [fourth path list](delta-uniformity.tsv) runs from `2a270df` to
`98dd29c346f437db05ab9000fb7c28055bf69a54` on 2026-12-16. The latter is
65 commits beyond the pin. The net change is 33 new Lean topics,
one new note, 110 modified Lean files and seven modified notes.
These are Krishnaswami’s new Lean proofs through
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`.

| Topic under `lean/SSA/Thread/` | Result |
| --- | --- |
| `PoolFreshSim.lean` | Rename runs away from a finite set with `fresh_sim`. |
| `PoolSloppyNames.lean`, `PoolSloppyAbsorb.lean` | Rename pools with exchanges and absorb a link into an exchange chain. |
| `PoolGuess.lean`, `PoolUnif2.lean` | Compare pool iteration with iteration on mapped loop states, including both infinite observations. |

For the latter comparison, let `τ` map the original state to the
second loop’s state. Both bodies are safe. Compare the first body
followed by remapping its back edges with the second body at
`τ a`, on the first invariant. Under `UnifHyp`:

- [x] `SSA.Pool.Le.unif'` lifts inclusion from the mapped loop
  to the original one. It needs no name retention hypothesis.
- [x] `SSA.Pool.Le.unif` and `SSA.Pool.Equiv.unif` use a
  first invariant of the form `namesPost J₀`, stable under
  permutations fixing the parameters, and `KeepsNames`. Every
  name supported by the original state occurs in the parameters,
  the mapped state or the owned part. A supported left inverse
  suffices by `keepsNames_of_leftInverse`.
- [x] [Public pool comparison](../guides/ssa-pool-comparison.md).
  Krishnaswami’s proofs are available for **both** safety rules.
  `UnifHyp` includes (W1), persistence, equivariance, no
  invention, support and invariant preservation. Compare a
  source round followed by the state map with the target round
  at the mapped entry. `showsFin_unif_equiv` gives agreement
  on ends and finite coverage from equality of these rounds.
  `Le.unif'` and `Le.unif` lift the respective one-way
  comparisons above. See `LeRev` for precise releases and
  `CEqLabRev.fixUnif_pool` for the revised label theorem.
- [x] **Negative** [Name loss](../guides/ssa-pool-uniformity.md).
  `notLe` and `notLeRev` separate safe loops at `DivAt`
  although the round square commutes. The projection drops a
  private key. The source can keep extending a chain, while
  the target would have to descend forever in a well-founded
  rank. The actions are persistent. `notLocal` shows that
  they fail locality.
- [x] [Safe pool classes](../../../Silmaril/SSA/QuotientIteration/README.md).
  `no_uniformity` refutes arbitrary maps even with a square
  commuting at every input and part. `Arrow.dagger_compare`
  recovers both finite tests and all four in reverse.
  `dagger_of_preserved` suffices for full equality at an entry
  whose supported invariant accounts for the discarded names.
- [x] **Negative** [Local actions and closed labels](../guides/ssa-local-pool-uniformity.md).
  `SSA.LocalPoolUniformity.Labels.counterexample` drops a name
  by a pure map to unit. The four validity premises and full round
  equation hold. Both feedback terms are valid. The restricted
  machine has only local actions and the labels use real instructions.
  `finiteAgreement`, `divAtAgreement` and `reverseLe` hold at
  every entry. In one observer both loops reach every finite
  checkpoint but only the source admits a single run with infinitely
  many marks (`linkedInfs`, `rankedNoInfs`). `Labels.notUnif`
  also excludes the revised rule. These are semantic label results.
- [x] [Autonomous suffix](../guides/ssa-local-divergence.md).
  `LocalDivergence.divAt` factors the observation into a finite
  prefix and divergence with no more environment moves. W1,
  locality and a good, known pool suffice. The frame can vary
  with a fixed table, outbox and live children.
- [x] [Feedback prefixes](comparisons/traces.md#feedback-that-drops-names).
  Under `UnifHyp` and forward round inclusion,
  `unif_divAt_of_reach_bot` handles any reachable thread
  at bottom. `unif_divAt` handles infinite tails inside
  finitely many rounds. Neither needs locality or retention.
  `liveBoundary_of_failure` requires any remaining failure
  to reach a live feedback boundary at every depth, retaining
  possible divergence there. The witnesses can vary with depth.
- [x] **Later** [First disclosure](../guides/ssa-local-divergence.md#names-on-the-interface-between-rounds).
  With the forward projected round order, reserve known
  names outside the initial target pool support.
  `loop_disclosure` prevents a first mention by output
  at any finite time. This is a support argument and
  does not select one infinite target run.
- [x] [Stationary test](../../../Silmaril/SSA/LocalDivergence/Stationary/Thms.lean).
  With forward projected round inclusion, `reachable_separation`
  reduces any failure at a position to one reachable pool with that
  environment state. `stationary_cuts` tests every target loop cut
  with the same children, shared table and frame. Under locality,
  `autonomous_cuts` would give divergence for each bottom cut
  but none for the uncut target. The artificial bottom itself
  can witness divergence.
- [x] **Restricted** [Finite branching up to renaming](../guides/ssa-local-divergence.md#a-coherent-infinite-run-under-finite-branching-up-to-renaming).
  `transfer_divAt` gives forward divergence at the requested
  environment position under `UnifHyp` and projected round
  inclusion. Require finitely many successor pools **together
  with their updated known sets** up to permutations fixing all
  previously known names. Test the exit sum with the target
  feedback type. No uniform bound on successors, branching
  restriction on environment moves, locality or name retention
  is required.
  [`choices_at` and `critical_choices`](../guides/ssa-local-divergence.md)
  narrow a potential failure to infinitely many relevant
  nominal outcomes of one active instruction. Reachability
  starts at the switched pool in a source context.
- [x] **Negative** [Autonomous divergence with local actions](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/ssa-local-divergence.md#counterexample-with-a-shared-lock).
  `SSA.LocalDivergence.Relay.counterexample` satisfies
  `UnifHyp` and full two-way projected round equivalence.
  A shared lock links workers using a key that the projection
  drops. `source_growth` gives one infinite run with no
  environment moves. `target_not_divAt` excludes every
  target schedule there. `reverse_loop` still holds.
  The local pick instruction offers infinitely many nominal
  alternatives. This witness is a pool tree. The earlier
  valid closed labels separate infinite marks only.
- [ ] **Comparison** Test divergence transfer at directly
  typed labels in the standard machine. The pool-tree witness
  uses a new instruction and supplies no such typing.
  To instantiate `transfer_divAt`, check finite alternatives
  at live instructions, including ghost replies. The
  [standard signature](../../../Silmaril/SSA/Krishnaswami/Std/Sig/Thms.lean)
  itself has only the four heap operations and binary choice.

Subsequently `3da96ed` imports the uniformity topics.
`0d57e4e` gives Krishnaswami’s proof of
`SSA.Ref.poolLaw_forkFork` with the revised safety rules via
`Thread/PoolLawForkFork.lean`. See the
[independent proof on the pin](concurrent.md#thread-laws).
At `cbe5c35`, `SSA.Machine.TEq.pool_end_link` in
`Thread/PoolSloppyEnd.lean` covers continuing after a first
segment in the revised (P7) argument.

## Fork preconditions and choice

The [fifth path list](delta-fork.tsv) runs from `98dd29c` to
`28edfc9acf0684441d624c08194b6a8cd73782f1`. The three
intermediate revisions received a statement comparison.
See [the later build](checks.md#source-results) on the
repaired aggregate. The net change from the pin now covers
152 paths, including 34 additional Lean topics.

At `8d5fdbb`, in `lean/SSA/Thread/PoolUnifEq.lean`,
`SSA.Ref.CEqLab.fixUnif_pool` applies to a **pure**
comparison map satisfying `CTm.KeepsNames`, with validity of the
terms and the equation for the loop bodies. It uses a restricted
`EqSem.UnifN`.

- [x] At `711cf0c` Krishnaswami implements **decision 43**.
  The child premise of `fork` and `forkTotal` includes
  `(P.assn.star F).ceil`. A child context must
  have this stronger input. `SSA.Ref.CDerOn.fork_pure` and
  `forkTotal_pure` in `lean/SSA/Conc/MetaDerived.lean` allow
  an entailed pure fact. See [the companion version
  and its limits](#rewriting-under-the-precondition).
- [x] **Decision 45** in `notes/concurrent/ghost.md` at
  `28edfc9`. Choice is a specification action of the signature.
  Its laws are obligations on instances. `observe` is the only
  ghost former. `exec` excludes specification code. `real`
  excludes ghost operations. These predicates need not coincide.
  In the [graph presentation](../guides/ssa-exec-ghost.md)
  `erase_effect` removes just the observation generator and
  `erase_attributes` preserves executability and gives reality.
- [x] **Negative** [Binary choice](../guides/ssa-exec-ghost.md).
  In Silmaril’s `SSA.ExecGhost`, `duplicate_counterexample`
  distinguishes two independent calls from duplicating a result.
  `flip_not_ro` uses a nonempty precondition. `flip_not_psiRo`
  excludes the concurrent read-only predicate on an equivariant
  machine. `flip_discard` holds for sequential may-observations
  with finitely supported branches.
- [x] (S12) [Closed erasure](../guides/ssa-exec-ghost.md).
  `typed_erasure` compares exits, faults, blocking and divergence
  for executable graphs with a safe source, fitting initial tokens
  and inhabited observation sorts. `same_runs` compares scheduler
  trees with finite functional observation prefixes preserving state
  and names. `projects_dagger` allows unguarded iteration.
  `closed_projection` extends the run comparison when a silent
  spin projects to bottom. Productive heads still require progress.
- [x] (S12) [Pinned threaded syntax](../guides/ssa-exec-ghost.md).
  `erase_defined` characterizes separation of computational
  operands from ghost variables. Exclude inhale, exhale, fresh
  ghost names and nonexecutable actions. `executable_derivation`
  uses a partial typing without effect transfer, locality and
  sound specifications, a fitting initial state and the support
  and nominal separation hypotheses. It compares all four closed
  observations. `executable_region` starts from semantic validity.
  `loop_unbounded` rules out finite-prefix erasure for a silent
  observation loop. `invalid_observation_counterexample`
  separates faults when the observation is invalid.
- [ ] **Obligation** Supply a projection and the safety and
  observation premises for each additional source syntax claimed.
  **Research** Seek open-pool choice and erasure laws under
  interference. The closed theorems do not imply these.

### Decision 46

Three further commits through
`dd053451293484c13aa1f3975142c444f40af087` on 2026-12-16
modify seven paths already in the inventory of changes.

| Changed paths | Result |
| --- | --- |
| `lean/SSA/Thread/PoolFreshSim.lean` and `PoolLawForkFork.lean` | At `d6353ec` the result about the whole part becomes `SSA.Pool.Known.supports_whole`. The existing name `supp_whole` denotes the result about memory. |
| `lean/SSA.lean` | At `fed6c40` the aggregate includes the additional fork, uniformity and first-segment results. |
| `notes/concurrent/{equations,syntax,theorems}.md` and `notes/lab-assertions-fork.md` | The notes track these proofs and distinguish the scope of the rule from that of the pool interpretation. |

Krishnaswami retains `fixUnif` **without** a name retention
premise in the derivation system. Typed thread equality has
unrestricted uniformity. For pool soundness of derivations
combining uniformity with thread laws, check name retention
at each use of the rule. The case of losing a name remains
open. Distinguish the revised rule from
[derivability in the pinned inner calculus](concurrent.md#judgements).

## Rewriting under the precondition

At `eedafd05162a627670eb52b5d80b53421d38898a` the
[source replay](checks.md#source-results) includes two more
topics. The eight commits after `dd05345` change eleven paths.
From the original pin the net difference covers 154 paths
and includes 36 new Lean topics.

| Paths after `dd05345` | Krishnaswami’s results at `eedafd0` |
| --- | --- |
| `lean/SSA/Conc/{MetaSimAt,MetaEtaVal}.lean`, `lean/SSA/Std/MetaRewrite.lean` | (S7) `SSA.Ref.CDerOn.rewrite_typing_at` and `rewrite_typing_lab_at` restrict equality of values to environments admitting a resource in the precondition. `SSA.Std.rewrite_typing_at` needs `NoInhale` on the body and `NoEqEffect` on the derivation. `SSA.Std.prod_eta_conv`, `sum_eta` and `sum_eta_conv` need `NoInhale` and `NoRoInv`. |
| `lean/SSA/Conc/{EqUnif,EqTEqUnif}.lean`, `lean/SSA/Thread/PoolUnifEq.lean` | `SSA.Ref.EqSem.UnifOn` factors out the predicate on allowed state maps. `UnifN` applies it to `SSA.Pool.KeepsNames`. The pool interpretation still requires that condition. |
| `lean/SSA/Thread/PoolSloppyPush.lean` | (P7) `SSA.Pool.push` transports an infinite run in the system with exchanges across a typed thread link. It can enlarge the name set and change the map of known names. |
| `lean/SSA.lean`, `notes/concurrent/{ghost,syntax,theorems}.md` | The aggregate and descriptions of the revised rules and proofs change accordingly. |

[Silmaril’s revised typing fragment](../guides/ssa-refined-concurrent.md)
uses separate switches for sharing facts with a forked child and for
effect transfer. `ceil_universal`, `child_subst`, `child_frame`
and `child_hole` justify the new premise under one enclosing fork.
With sharing, congruent thread effects and no effect transfer,
`rewrite_typing` transports typings under a local equality.
`prod_eta` and `sum_eta` compare both directions at the same mode
and effect. Changes to a total inhale need availability.
**Negative** `total_rewrite_fails` uses an unavailable inhale away
from the precondition. Even allowing sharing and effect transfer,
there is no total typing after the change.
This fragment has its own `Updated` relation. Soundness for all its
equations and arbitrary contexts would need a separate proof.

These are results about the revised calculus. The original
[(S7) counterexamples](concurrent.md#judgements) and
[Silmaril proof of (P7)](concurrent.md#pools) concern the pin.

## Source changes of 16 December 2026

The pin for **Neel Krishnaswami’s** *ssa-v2* remains
`80df7eaef18731316a51ccf036a32b6eb662b033` (15 December 2026).
These later revisions are descendants on `master`. Counts exclude the
root `lean/SSA.lean`. “Reached” counts transitive topic imports from
that root. Dates and times are UTC.

| Source revision on 16 December | Topics | Reached | Level of comparison |
| --- | ---: | ---: | --- |
| 01:23 · `eedafd05162a627670eb52b5d80b53421d38898a` | 531 | 531 | [Source replay](checks.md#source-results) |
| 03:28 · `418a92e2115fbe42c3517ba368f32d789c8cb00f` | 576 | 575 | [All topics in the public adaptation](../guides/ssa-krishnaswami-dec16.md), including `lean/SSA/RA/SafeTotLaws.lean` omitted by the source root. |
| 03:33 · `8acdeb8127e2aba39c2a4347d762f849bf763fbc` | 580 | 580 | Path and import comparison. |
| 03:47 · `b38772309c535fd1b8fd0c80639f50b3617641aa` | 583 | 583 | [Public extension](../guides/ssa-krishnaswami-b387.md) of the later calculus. See below for the checked scope. |

At the last revision, relative to the pin, 178 commits give a net
difference of 270 paths. Of the Lean files 96 are added, 138 changed
and eight removed. There are eight added and thirteen changed
Markdown files, six additional papers and one other changed file.
The four additional topics from `418a92e` to `8acdeb8` are
`lean/SSA/RA/{LawsTree,ViewUp,ViewUpStd}.lean` and
`lean/SSA/Thread/PoolLawForkPast.lean`. The next six commits add
`lean/SSA/Conc/Local.lean`, `lean/SSA/Std/EqPoolThr.lean` and
`lean/SSA/RA/ViewUpTot.lean`. Compare the supported thread motion
premises and the view condition in total mode. These counts describe files.
For proof coverage use the separate public imports.

| Source paths added or revised after `eedafd0` | Concrete comparison |
| --- | --- |
| `lean/SSA/Conc/{Flip,MetaCong,MetaEtaLab,MetaFix,EqTEqPool,EqTEqSound,EqPoolBridgeInf}.lean`, `lean/SSA/Std/FlipAx.lean` | Compare the changed signature, effects and equation flags with [pinned soundness](concurrent.md#adequacy). Keep the earlier ghost and release rules available for the pinned examples. |
| `lean/SSA/Thread/{PoolSloppyInf,PoolLawForkFirst,PoolLawForkPast,PoolShows}.lean` | Check both directions and all four pool tests for each revised fork premise. Compare with the [typed laws and failed unrestricted field](concurrent.md#thread-laws). |
| `notes/concurrent/ra/`, `lean/SSA/RA/{View,Hist,Mem,Can}.lean` | [Public histories](../guides/ssa-krishnaswami-dec16.md) use **positive** timestamps. `RAV.erase_split_unique` lifts a split of the erased heap. The [older raw-store repair](comparisons/ra.md) uses zero messages. A direct identification of timestamp conventions needs a proof. |
| `lean/SSA/RA/{Act,Sched,Safe,Closed,Adequacy,PoolAdequacy,Typed,ConsTotLaws,SafeTotLaws}.lean` | Compare safety, total progress and adequacy with [certified pools and private CAS](../guides/ssa-ra-model-bridge.md). Test faults, blocked runs, exits and divergence separately. |
| `lean/SSA/RA/{LawsTree,ViewUp,ViewUpStd}.lean` | Check which tree observations survive increasing a view, including a stale read, and when two directions are justified. This is separate from the [finite Sail comparison](integration.md#memory-and-races). |

### Three different contracts at 418a92e

The [public module map](delta-dec16.tsv) includes the changes
since the pin and since `dc29232`. Its `header` column can
point to an earlier version. Apply the longest matching
component prefix from the [name table](dec16-names.tsv) **once**
to find the public declaration. For the full version use
`Silmaril.SSA.KrishnaswamiDec16.Thms`. The [port comparison](../guides/ssa-krishnaswami-dec16.md#source-comparison-and-checks)
reports 16,451 matched public source-associated types, including
9,910 explicit theorems. Proof bodies can differ. See the
[public replay](checks.md#additional-results) for the separate
kernel and import tests.

| Question | Public result and hypotheses |
| --- | --- |
| Does revised typed equality imply pool equality? | `Machine.TEqRev.equivS` includes infinite observations with W1, persistence, equivariance, no invention and growing posts. `Pool.EquivSRev.fork_first` also needs totality on every admissible child split, locality and the parent stop condition. This revision discharges 13 of 15 term-level thread laws. The outstanding fields here are `forkFirst` and `forkPast`. |
| Do flagged derivations preserve safety or equality? | `Ref.CDerOnD16.sound_ra` proves safety, including both endpoints of equations. `RAV.ctxEq_inner_std` gives equality of erased outcomes in typed contexts for flag false and valid action equations. `Std.teqAt_axD16` supplies the standard instance. Inspect `Ref.CDerOnD16.ctxEq_thr_ra` for the additional law, determinism and uniformity premises. |
| Does a closed standard derivation give a history triple? | `RAV.run_triple_std` and `run_tripleTotal_std` exclude the two typing rules transferring effects. The input must satisfy the precondition with the initial obligation. The total post restores it. **New Silmaril proof** `RAV.Over.poolTripleTotal_iff` characterizes totality by framed SC totality and absence of reachable RA faults at every current start. It tests blocking separately from divergence. |

- Use `CTmD16` and `CDerOnD16` with the later model.
  Observation is the retained ghost constructor. Binary choice
  is a designated action. The signature, fork premises and
  precision rule at release differ from the pin.
- `RAV.step_read_race` faults on a stale ordinary read.
  A successful write replaces the history at a later time.
  The [unlocked protocol](assertions.md#ra) uses the pinned
  raw machine with a choice of readable messages. It gives
  no atomic-location protocol for the later exclusive cells.
- `RAV.over` realizes the comparison with the revised SC
  machine. `Over.rSafeDTot_iff` uses currency, support and
  growing posts. **Negative** `not_rSafeD_view_mono_write`
  refutes preservation of arbitrary history-sensitive safety
  under view increase. `RSafeDTot.frame_sem` requires an
  appropriate monotone predicate.

### Fork motion and contextual equality at b387723

At `8acdeb8` Krishnaswami proves the pool equation for fork-past.
At `7887549` he proves both term-level fields. The
[public extension at `b387723`](../guides/ssa-krishnaswami-b387.md)
uses the **same** December terms and record. Import
`Silmaril.SSA.KrishnaswamiB387.Compatibility.Contexts.Thms`.

- `Pool.EquivSRev.fork_past` moves a fork across a local
  parent prefix total on its part of every admissible split.
  Both trees must be return-safe. `Ref.poolLaw_forkFirst`
  instead uses totality of a local child with pure facts from
  the precondition. `Ref.poolLaw_forkPast` uses totality
  of the local parent prefix. Keep both endpoint validities.
- `Std.poolThreadLaws_std` supplies **all 15** fields,
  using W1, equivariance, no invention and local actions.
  `Std.CEqD16.out_ctx_std` compares outcomes in typed
  contexts and excludes faults. **New Silmaril proof**
  `RAV.ctxEq_std_of_noDet_noFixUnif` compares erased RA
  observations for **either** flag with outer determinism
  and outer uniformity disabled. If enabled,
  `RAV.ctxEq_thr_std` requires proofs of those rules.
- The [raw pinned record](concurrent.md#thread-laws)
  still has a counterexample. Even the revised record
  alone cannot prove arbitrary pool uniformity.

### History frames and erased results at b387723

Import `Silmaril.SSA.KrishnaswamiB387.Thms` for **all 583 topics**.
Use [the 26 changed paths](delta-b387.tsv) first, then
[the 418a92e manifest](delta-dec16.tsv). Combine the
[nine additional prefixes](b387-names.tsv) with
[the earlier ones](dec16-names.tsv) **before** applying the
longest match once. For example,
`SSA.Ref.CDerOn.run_triple_ra` maps to
`SSA.Ref.CDerOnD16.run_triple_raB387`. The
[public comparison](../guides/ssa-krishnaswami-b387.md#verification)
reports 16,625 matched types, including 10,031 explicit theorems.
The earlier judgments remain available.

The following results of Krishnaswami are in `SSA.RAV`.
[The proof index](../guides/ssa-krishnaswami-b387.md#which-ra-observations-survive)
also distinguishes the new Silmaril consequences.

| Test | Established at this revision |
| --- | --- |
| RA-S and RA-T1′ | From current owned memory, `safeRet_exits_sub` preserves the original history frame of a closed return-safe program. `safeRet_exits_frame` also finds a representative fresh for a given finite set. With supported posts, `safeRet_poolTripleF` and its total counterpart test the **erased owned part**. `run_triple_stdB387` and `run_tripleTotal_stdB387` retain the earlier typing restrictions. **New** `safeRet_poolTripleF_iff` and `safeRet_poolTripleTotalF_iff` give converses under closed safety and support. |
| RA-D and RA-X | `Over.MsgOrder.rSafeD_up` and `rSafeDTot_up` allow growth of message and thread views, keeping locations, timestamps, payloads and tokens fixed. Require support, currency, upward-closed formulas implying currency, and posts respecting the order and growth in known names. `lastVwPost_not_up` detects the missing condition in the earlier counterexample. |
| RA-Q | The six action-tree laws in `RA/LawsTree` compare **erased** ends at current views with a fixed frame and the specified ownership and name bounds. `commute_alloc_names` refutes dropping the name condition. `rSafeD_write_write_iff` uses lifted assertions and posts to delete or insert a preceding write even in the safety test with changing frames. |

The [six negative tests](comparisons/ra.md#the-six-heap-equations-at-exact-stores)
use exact outcomes of a different machine. New Silmaril results
for the **later** history machine answer the following questions.

| Question | Evidence and limit |
| --- | --- |
| [Whole-lock views (RA-V)](../../../Silmaril/SSA/RAVLock/README.md) | `Lock.rinv_insufficient` refutes the snapshot assertion for arbitrary annotations. `Tracked.reaches` gives a backed annotation, up to names, along finite prefixes from a closed return-safe start with current owned memory and compatible frame. A whole owner already dominates the free lock’s publication. Its acquire leaves its view unchanged. Release can publish a larger view. |
| [Open pools (RA-O)](../../../Silmaril/SSA/RAVPool/README.md) | `OpenPool.Calibrated.shows_iff` compares full public ends, coverage, divergence and infinite marked moves by simulations of the history states. `refines_iff` and `related_iff` need currency, known support, monotone stop posts and safety. Environments cannot distinguish realizations by hidden histories. See the [later raw-publication counterexample](README.md#results-published-after-the-replay). |
| [History compression (RA-F)](comparisons/ra-f.md) | `SSA.RAF.trace_iff` and `reachesFault_iff` compare finite non-atomic action and fork schedules with globally fresh allocation, hidden initialization and translated clocks. The comparison preserves the possibility of a first fault after the same prefix. Splitting allocation from initialization can change fork behavior. |

For [closed programs (RA-F)](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-v2/comparisons/ra-programs.md),
`SSA.RAF.Program.region_agrees` compares every closed standard
region from empty memory and one main thread. Compact RAV and
a non-atomic archive agree on reachable faults, possible divergence
and returns tested by equivariant predicates on the value and erased
heap. A fault on any run collapses `outR`. No CSL derivation is
required. Freshening matches compact runs against the archive's
globally reserved names. Each allocation hides the marker and first
data write together.

**Negative** `Initialization.exposure_distinguishes` moves a fork
between the marker and the first write. Neither program reads early.
Only the delayed program can fault **after** initialization. The
child inherited the marker clock and its write conflicts with
the parent's first data write. The private translation is intact.
[Guarded Sail programs](integration.md#memory-and-races) use
a different observation and fixed names.

General changing-frame equivalence (RA-G), history-sensitive observers,
atomics and unrestricted λRN programs remain separate questions.
The pinned import stays `Silmaril.SSA.Krishnaswami.Thms`.
The original source replays in this guide end at `eedafd0`.
