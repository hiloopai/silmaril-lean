# Concurrent contexts in Neel Krishnaswami’s SSA

**Neel Krishnaswami** wrote the calculus, machine and pinned proofs at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
[declaration index](../declarations.tsv). The proofs and counterexamples in
`SSA.ContextsComparison` are new Silmaril contributions.

For the later grammar over partial SC run triples, see
[filling programs typed on runs](run-cong-holed.md).

## Adequacy

Compare concurrent model §§5.11–5.13, theorems P4, P6–P7 and T1–T5.
The two positive T3 results use **either** standard equation flag, even
with effect transfer inside the derivation. Neither needs a depth bound.

| Claim | Evidence and scope |
| --- | --- |
| D1–D7, D13(a), T1/T1′ | [Safety and total progress](../../guides/ssa-closed-pool-safety.md) use the tree monad, framed triples, determined splits and preservation of a good pool. Closed standard total progress requires restoration of the initial obligations. K8 ranges over all schedules. |
| D8–D12, T2/T4 | [Mixed soundness](../../guides/ssa-outer-soundness.md) uses valid specs, signature laws at typed equality, local equivariant actions, no invention, W1, W2 and precise locks. Inner equations allow effect transfer. P7 yields pool equality. Unrestricted outer transfer fails for all three predicates. Embedded trees admit reflection if empty tokens are admissible at each tested heap. |
| D13(b), T3, pinned grammar | [`pinned_ctxEq`][api] applies P6 to both valid regions and their pool equality. `Pool.Fill.CtxEq` quantifies over safe non-stopping `Pool.Holed` programs with an initially empty token part, known filling, heap and frame names, and compatible heap frame. |
| T3, typed syntax | [`typed_out`][api] uses [coverage](../../guides/ssa-context-holes.md) and P5. Any typed region context, admissible environment, heap with empty tokens and an allowed obligation, and compatible frame suffice. Both runs are fault-free and have identical outcomes including divergence. These observations omit deadlock. |
| P4/T3 representation | **False in general, even for scheduler outcomes.** [`Opaque.no_typed_representation`][opaque] uses one entry and one compatible frame. In the standard heap example [`not_holed`][api] refutes exact representation and [`Observed.represents`][observed] gives an observational representative. Both contexts have exact coverage on obligation-independent fillings. |
| T5 | [`EffectResults.standard`](../../guides/ssa-effect-results.md) starts a closed single-exit typing with empty tokens. Nonblocking gives some outcome, determinism a singleton (possibly divergence), read-only an unchanged heap and no bound names on exit. Possible progress allows blocked paths. |
| Converse of P6 | [`ConcurrentCompleteness.not_complete`](../../../../Silmaril/SSA/ConcurrentCompleteness/README.md) separates closed observations from open ends recording live lock formulas. Hiding formulas or requiring destruction changes the question. |

### Exact trees and scheduler outcomes

The [context][defs] inhales a cell at its argument, with contents zero
or one, then calls the hole. Either transition returns unit. The context
typing frames the obligation away on zero and passes it on one. The
hole's contract admits the corresponding token only. Both a return and
a silent infinite loop have the same partial typing and effect.

Suppose a single pinned program agrees with plugging these two terms
at address 1 on the empty heap. Give it a valid filling that returns
without the token and loops with it. [Path replay][replay] through
every constructor, including least fixed points, forces a returning
path on zero. The resulting tree sees the same unit response on one.
Replaying there forces the loop substitution to return. This contradicts
its denotation. [`no_representation`][api] allows arbitrary known names
and both postconditions.

**The same context has a safe observational representative.** At every
argument, [`representative`][observed-defs] keeps the inhale and reads
the owned cell before the call. The read chooses `Obs.none` on zero
and `Obs.obs ⊤ ∅` on one. The new node changes the tree. It leaves
even the open pool equivalent for each valid semantic region filling.
No name, heap cell or action is added to the machine's signature.

| New result in [`Observed`][observed] | What it requires or establishes |
| --- | --- |
| `read_eq`, `read_equiv` | For a known owned cell and part, the [standard read][read] agrees with returning its value. A supported call with the resulting token agrees with reading then calling. Its filling may depend on the token. |
| `dispatch_holed`, `dispatch_equiv` | A non-stopping prefix must establish [`Ready`][observed-defs] at every return. The cell selects a token satisfying the input contract, and that token's output contract implies the desired postcondition. Address, environment and selector have known support. Bind congruence hides the extra read when the filling ignores the token. |
| `represents`, `representative_out` | [The choice proof][choose] derives readiness from the inhale rule. One program has the original `Pool.Holed` certificate, including for token-dependent substitutions. On every valid equivariant region filling it agrees with the context at every known compatible frame. For syntactic regions both runs are fault-free on **any** starting heap. |
| `Represents.transfer` | In any model, a representative transfers the original `Pool.Fill.CtxEq` to plugging at this entry. The heap and frame must have known support and a join. This uses no hypothesis of open equivalence. |

### Changing the hole contract throughout a safe program

The [two contracts][reindex-defs] for the example have **the same
closed contextual equality**. Under `pre`, the hole receives the
obligation on one. Under `cells`, the caller always keeps it.
[`typed_cells` and `exact_cells`][reindex] type the same context and
give an exact representative at the latter contract. Thus equality of
the closed tests does not settle representability as an exact tree.

| New result in [`Reindex`][reindex] | Scope |
| --- | --- |
| `frame`, `inline` | Any machine. [Frame both exits][inline] and replace each hole by a safe program at its unframed contract. The replacement must preserve support bounds on fillings. The proof covers both branches of a fork and every loop round. |
| `tail_represents` | Equivariance and W1 suffice for `.sletL (.lam .hole) c`. At a valid entry, [`TailPre`][reindex-defs] checks the prefix's specified returns. The resource split may depend on the part. A supported function of the returned value selects the input token and all framed returns satisfy the surrounding label. |
| `Accepts.holed`, `.equiv`, `.out` | At each permitted input to `L, U`, an owned read must select an input to `K, P` on the same part, with its postcondition included in the caller's. [Adaptation][adapt] preserves the pinned grammar and postconditions. For valid semantic regions it preserves open observations and hence the non-stopping scheduler tests. |
| `Accepts.ctxEq`, `.represents` | Closed equality transfers from `K, P` to `L, U`. A representative transfers in the opposite direction. Neither requires two fillings to be open-equivalent. |
| `ctxEq_iff`, `represents_iff` | For `pre` and `cells` [both selectors work][cells]. Every pinned test translates, uniformly in the filling. For any syntax and entry with known heap, a representative exists at one contract iff one exists at the other. A [safe bare hole][distinguish] separates `finish` from `repeatForever` by return versus divergence. |

[reindex]: ../../../../Silmaril/SSA/ContextsComparison/Reindex/Thms.lean
[reindex-defs]: ../../../../Silmaril/SSA/ContextsComparison/Reindex/Defs.lean
[inline]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Reindex/Inline.lean
[adapt]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Reindex/Adapt.lean
[cells]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Reindex/Cells.lean
[distinguish]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Reindex/Test.lean

### Which context comparison?

* The pin's [P6 test][p6] uses the whole scheduler `out` after erasure
  and initialization. Fault is the outer `none`. In a nonfaulting set
  an exit records the result and heap up to bound names, and an inner
  `none` denotes possible divergence. A blocked path adds nothing.
* [`ConcurrentCompleteness`][cc] already refutes the converse for all
  pinned tests (`not_complete`). The same valid pair also agrees in
  explicit recursive hole trees (`treeCtxEq`) and all syntactic contexts
  (`out_context`). The open comparison sees the final lock formula.
  Combining those three tests cannot recover open equivalence.
* [`le_iff_contextLe`][context] uses open tests even at the bare hole.
  [Recursive substitution][rec] has its own certificate. Neither proves
  expressibility of every typed context by the pinned inductive formers.

### Uniform representation fails in the parametric calculus

Fix the hole type and an admissible entry with no thread tokens. Can one
non-stopping `Pool.Holed` program match the plugged context's `out` on
every valid syntactic region and every known compatible frame?
**No.** [`Opaque.obstruction`][opaque] allows any known names and
return postcondition. One frame and three regions of the same partial
type and effect suffice. [`no_representative`][opaque] also refutes
[`Observed.Represents`][observed-defs], which tests semantic fillings.

The [model][opaque-defs] has two exclusive nameless resources. Start
with red, the token `obs ⊤ ∅` and blue as the external frame. The hole
requires that token on red and `obs ⊤ {0}` on blue. The [pinned
`postD`][postd] existentially quantifies the exit lockset. On a jump
back to the loop it therefore permits either piece with the **same
reply**. Exchanging ownership and frame leaves the whole state
unchanged. The three substitutions are pure jumps. No actual exchange,
lock acquisition or new opaque instruction is needed.

| Region bits | First argument (left) | Second argument (right) | Plugged loop's entire closed outcome set |
| --- | --- | --- | --- |
| `true true` | Advance to right | Exit | Unit return, unchanged state, no bound names |
| `true false` | Advance to right | Repeat right | Divergence only |
| `false true` | Repeat left | Exit if called | Divergence only |

**Why every representative fails.** By [`one_argument`][opaque], if
the program can return on the first row, agreement at one argument
with the allowed token keeps a return possible. One of the other rows
always agrees there. The proof uses only membership of a return in
the nonfaulting `out` set.

* [`posted`, `no_common_token`][opaque] explain the ambiguity. After
  one call the continuation must be safe for both splits. [Replay][opaque-split]
  first keeps calls at the red token fixed, then keeps those at the blue
  token fixed. The intermediate filling is valid and token-dependent,
  as permitted by the original `Pool.Fill.Has`. Agreement with plugging
  is tested only on syntactic regions.
* [Composition][opaque-query] covers arbitrary binds and all finite
  loop rounds, including silent ones. The [scheduler proof][opaque-sched]
  allows ghost steps and fresh names. The frame prevents ownership of
  the entire thread invariant, so neither fork nor lock creation is
  available. Initially there are no handle or lock tokens.
* [`typed_on`, `typed_region`, `valid`, `covered`][opaque] certify the
  example. The model satisfies W1, W2, locality, equivariance, no
  invention, valid instruction specifications and precise thread formulas.
  It uses Krishnaswami's `Model.restate` with scheduler choice as its
  only enabled base instruction. All concurrent ghost operations remain.

This settles uniform representation over the pinned **parametric**
models. Existence for every context of the standard heap machine
alone remains open. A failure to represent three tests jointly gives
no pair equal in every pinned test and separated by typed syntax.
Neither P6 nor T3's implication for derivable equations is refuted.

[opaque]: ../../../../Silmaril/SSA/ContextsComparison/Opaque/Thms.lean
[opaque-defs]: ../../../../Silmaril/SSA/ContextsComparison/Opaque/Defs.lean
[postd]: ../../../../Silmaril/SSA/Krishnaswami/Conc/Valid/Defs.lean
[opaque-split]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Opaque/Split.lean
[opaque-query]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Opaque/Query.lean
[opaque-sched]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Opaque/Scheduler.lean

[observed]: ../../../../Silmaril/SSA/ContextsComparison/Observed/Thms.lean
[observed-defs]: ../../../../Silmaril/SSA/ContextsComparison/Observed/Defs.lean
[choose]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Observed/Choice.lean
[read]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Observed/Read.lean
[p6]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolHolesAdequacy/Defs.lean
[cc]: ../../../../Silmaril/SSA/ConcurrentCompleteness/README.md
[context]: ../../guides/ssa-context-holes.md
[rec]: ../../guides/ssa-pool-contexts.md

## Laws

Compare concurrent equations §4, proofs L1–L4 and model §§5.8–5.13.
Names below use `SSA`, in particular `Ref` for the typed calculus.
[The rule list][rules] distinguishes premises about typing from premises
about values, assertions and effects. In particular `CDer.law` checks
both endpoints. [L2 and its corrections](../concurrent.md#thread-laws)
concern the **outer** flag only. The other laws work at either flag.

| Source claim | Proof and hypotheses |
| --- | --- |
| L4 §§4.1–4.3 | [`VEqv.val_eq`][embed] interprets the pure congruences and β/η rules. A signature value equation needs equality in the model. `Model.val_subst` then gives every instance. `CDer.rewrite` only tests inhabited inputs. `CEqReg` and `CEqLab` in `Conc.EqSem` give equivalence on valid terms, narrowing and framing. Region consequence restricts the input, disjunction takes its union, false permits any pair, and `ex` forgets the witness names. Label subtyping is contravariant on entry conditions. |
| L4 §§4.4–4.6 | [SameTree][identities] proves projection, pairing, top and function η, application, value and stoup substitution β, product and sum β/η, empty elimination, unfolding, naturality and diagonal **as tree identities**. `CEqReg.of_eq` or `CEqLab.of_eq` needs one valid endpoint. `EqSem` supplies bind, frame, iteration and thread congruence. `Conc.EqSem` and `Conc.EqCong` also handle binders, both case arms, fresh and ordinary operations, ghosts and all thread continuations. `OuterSoundness.mixed` interprets every constructor. `EqSem.ofSafe` alone compares no observations. |
| L4 §§4.6, 4.11 | `CEqLab.fixUnique` needs a valid base, body valid at strictly lower recursive entries for an equivariant well-founded relation, and an unfolding equation. [Derived][derived] proves `variant` from the commuting square and partial validity of the second body. No totality premise on the mediator. Its other semantic rules work without substitution closure. |
| L4 §4.11 label and branch derivations | [Calculus][calculus] uses substitution-closed laws. `extensional` derives both η expansions by weakening the effects. `meet` and `exists_label` work at any label shape given partial endpoint typings at the target (use `CDer.meet` or `exLab`). `dead_block` needs no typing for the unreachable labels. `branch` takes only a live-arm typing and a known left injection wherever the input is inhabited. |
| L4 §4.11 reads | [Stores][stores] gives derivations in the pinned calculus. `forward` consumes two partial suffix typings. Use `read_cell` for read–read, `write_cell` for write–read, `alloc_cell` for allocation–read or `frame_cell` for an arbitrary primitive. `write_back` drops a write of the value just read. |
| L4 §4.11 dead code | `dead_read` hides the value witness and needs only the suffix typing at arbitrary contents. `dead_store` also requires the suffix equation with havoc at **all** contents. `dead_before_havoc` discharges that equation by idempotence, including for a jump following the havoc. `Calculus.dead_up_to` substitutes a transformed receiver in both programs. The original receiver need not ignore the cell. `havoc_case` distributes the prefix over a pure case split by tree identity. |
| L1 §§4.7–4.8 | [Heap laws][heap] use `Std.agreeAt_ax` then `teqAt_ax` or `poolEqAt_ax`. Read and writing the same value need the known cell. Repeated writes, allocation then write or free, write then free, allocation as fresh inhale, free as exhale, read as observation, write then havoc and havoc then free of the **same** cell need valid endpoints. |
| L1 action exchange | `Std.ax.commute` separates both instantiated spec preconditions within the input, weakens arguments and swaps the continuation. `Machine.agreeNom_commute_local` uses equivariance, no invention, W1, support of arguments and heap, equivariant result pairing, both local actions fault-free on their own parts and **nonempty** results wherever defined. The standard heap discharges these conditions. |
| L1 §4.8 | [Ghost laws][ghost] use `AgreeAt.poolEqAt` (P9a) after moving-frame agreement. Observe requires functionality and a witness, weaker exhale must determine the split, exchanges require independent binders, determinate exhales and functional observations. Fresh generation discards or commutes with each step. Fresh generation by inhale needs surjectivity onto locations. Cancelling a peak needs availability (fresh availability after new) and a determined split. Havoc absorption uses implication and determinacy of the larger footprint. |
| L1 §4.9 | [UpTo][upto] proves partial typing, congruence, idempotence and weakening of ignores for a determinate footprint with substitution-closed laws. [`Calculus.hv_idem`, `ignores_weaken`, `hv_app` and `ignores_app`][calculus] derive the arrow laws even for footprints depending on the argument. Introduction uses typed substitution. Elimination uses absorption by the receiver. Both work for regions and labels with explicit endpoint typings, without assuming unrestricted stoup substitution. |
| L3a,e §4.10 | `segLaws_ro/det/nb` cover return, frame, bind and iteration. `EffGens.std` checks primitive generators under valid specs, local equivariant actions, no invention and W1. `PiSafe` checks segments, thread generators and continuations, including the fork child. `thrGen` forbids acquire and join for every predicate. Fork, detach, newlock, release and destroy admit only nonblocking. Stop is unrestricted. |
| L3a names | `psiDet` requires one outcome per fixed frame. `psiRo` requires moving-frame agreement with bottom or one return. `psiNb` requires fault freedom and possible completion or divergence at each reached observer position. [`nb_base`, `exit_names`][names] recover the missing bound on names from support, persistence, W1 and no invention. Projection needs safety on the owned part. The bound excludes names fresh only for the observer. |
| L3b,c,d | `EffAt.ro_ends`, `CEffReg.roInv` preserve the part including the obligation. `poolRoLaws` allows duplicate and commute on partial read-only prefixes with unit exit effect. Discard additionally needs total typing. [Determinism](../../guides/ssa-deterministic-rule.md) needs both nonblocking, right total and deterministic, and typed refinement. |

`sat_ofPool_inner` needs equivariance, no invention, local actions, W1,
W2 and pool equality for every valid signature axiom. It does **not**
supply a missing signature law. In particular the two general action
schemata involving havoc in §4.8 are absent from both `CLaw` and
`Std.ax`. [Motion][motion] validates both semantically.
[ActionRules][action] adds precisely these schemata to a **separate**
standard signature. Derivability from the pin alone is undecided.

| Independent action and determinate havoc | Evidence |
| --- | --- |
| Exchange | `commute` exchanges the action with havoc along moving frames. The known names support the input, family and action. The action is defined on the remainder, local and never blocked when defined. Require W1, equivariance, no invention and `NoFree` (a part cannot gain compatible frames). No availability assumption on the inhale. |
| Absorb an earlier havoc | `past` uses W2 in place of `NoFree`. Move the final exhale left across the action, cancel the first havoc against it, then move the exhale back. |
| Region equations | `commute_region`, `past_region` use a valid spec and the separate footprint and action precondition. `standard_commute` (except free) and `standard_past` (all five primitives) give both `TEqAt` and `PoolEqAt` on valid endpoints, including threaded suffixes. |
| Guard comparison | `ActionRules.noFree_iff` identifies `NoFree` with [parallel §7](parallel.md)’s `NoRelease` under W1 and persistence of the primitive. A successful step beside a frame projects to a successful step on the fault-free part alone. |
| Derivation at either flag | `ActionRules.exchange` and `absorb` build both endpoint typings from one partial suffix typing at Q ∗ Post ∗ F. Input is Q ∗ Pre ∗ F. `ignores_op` propagates a suffix’s absorption equation back across any primitive, including free. The [primitive rules][schemata] also accept arbitrary entailing inputs with separate endpoint typings. |
| Composition and T3 | `of_pinned` embeds every pinned derivation. `frame_closed`, `subst_closed` preserve the guards. `mixed` checks inner effect transfer at any depth. `region` gives both validities and open equality. `ctxEq` uses the pinned grammar. For typed contexts use `out_of_covers (ActionRules.sound h) (ActionRules.covers hc)` or `Std.covers_std hc` for a pinned context. |

**Why exchange needs the guard.** In the new [typed §4.13
example][free], havoc restores exactly 1 ↦ 0. Free removes 2 ↦ 5.
`typed`, `inhabited_input`, `precise` and `independent` discharge
every other premise. `fixed` computes the same unit exit and heap
in both orders. `sequential` covers every input and fixed frame.
Free first leaves both cells absent at the intermediate exhale.
Havoc first retains at least one throughout. By `reachable_room`,
open refinement must match the possibility of installing a frame
holding both cells. `separated` refutes this direction using finite
coverage and [P9b](../corrections.md#after-the-pin).
`not_pinned` and `not_derivable` exclude both flags in the two
signatures. `repeated` derives absorption on exactly this input.
This argument uses an open observer and needs no alternative heap
in the havoc assertion.

### Historical L2 and the earlier parallel calculus

* [Historical][history] reconstructs the removed **absence test** in
  isolation. Distinct handles, one stopped with the empty part, one
  running, no competing finisher. `join_join` needs the empty part
  admitted, `detach_join` the singleton empty postcondition. Only
  removing the stopped entry first reaches the observer's mark.
  `both_safe` certifies the pinned subjects with both names known
  and the singleton postcondition. `stop_needs_token` rules out this
  observer in the pin, even on a missing entry. This is a finite
  experiment using pinned subject moves, without reconstructing an
  entire prior machine.
* Parallel §6.1, `InhalePar.par_seq_fails` compares exits with havoc
  **first**. Freeing a distinct cell lets a precise disjunction reclaim
  both cells. The havoc contains inhale, excluding `forkFirst` for
  that child and `forkPast` for that parent prefix. Moving a total
  local free first is the other order. The example also explains the
  no-free restriction on commute-havoc. [`free_havoc`][par] refutes
  refinement from free-first to havoc-first in a stationary pool.
  [`orders_safe`][par] proves both orders safe.
* Parallel §6.3, `InhalePar.par_not_congr` tests two locations
  separately or simultaneously. The competitor takes one before
  giving the other up. Only the separate tests can exit. Equality
  in all **fixed** frames misses this schedule. [`tests`][par] refutes
  pool refinement by switching the frame between the two tests.
  [`tests_safe`][par] proves both safe on every owned heap. The input to
  `congFork` is a child equation, which by T2 entails open pool
  equality. [§4.13](../../guides/ssa-heap-interference.md) gives distinct,
  typed single-cell failures detectable even by finite coverage.

Both new comparisons embed the **original** `GhostHeap.HM` trees into
the pinned pool semantics by `Tree.thrF`. Take distinct known locations,
empty tokens and any equivariant formula interpretation. The proofs use
Krishnaswami’s [later P9b](../corrections.md#after-the-pin). These
are semantic counterexamples at the earlier machine. They do not
assert syntactic derivability in the standard typed signature.

### Scope of §4.14

[Pure pool simulation](../corrections.md#after-the-pin) works with name
retention. [Dropping a name](../../guides/ssa-local-pool-uniformity.md)
can preserve finite agreement yet lose infinite interaction. A square
at pool equality does not imply a tree identity. Preserving resources
alone does not suffice if the mediator can erase names.

| Deferred equation | [New typed results][feedback] |
| --- | --- |
| §§4.6, 4.14 fix-sim | **False** even in the standard heap. Both rounds immediately take the back edge. `give_typed` exhales an exact cell in total mode with deterministic and nonblocking effect. `simulation_square` derives the square by projection β. `simulation_fails` refutes the conclusion at pool equality. [`variant`][derived] repairs it with a decreasing first loop. |
| §4.9 fix-ignores | **False** even for a deterministic original loop. `ignores_premise` derives absorption for the body with havoc before the back edge, by projection β, application β and idempotence. `masked_typed` checks both sides. `ignores_fails` refutes absorption by the original loop. This does not affect [sequential M9](resources.md). |
| §4.9 repair | `ignores_variant` applies to any valid transformer of the invariant in any `EqSem`, with equivariance and W1. Require a valid base, the modified body's absorption equation and a well-founded equivariant variant on the **original** body. Unfolding the modified loop proves that it absorbs the transformer. Variant simulation identifies the loops. No idempotence, totality or second variant is needed. `havoc_variant` instantiates the rule for an arrow with a determinate footprint and proves validity of the transformer. |

Both counterexamples start with **1 ↦ 0**. The original silent loop
never gives this cell up. Exhale or havoc before the loop lets a
competing thread inhale it. [Finite coverage][ownership] already
detects this. Both conclusions have typed endpoints. The two
`_not_derivable` results exclude either equation flag. The observation
compares open pools, without asserting distinct closed exits.

**Research.** Simulation by a non-pure mediator preserving both available
resources and names without a variant, independence beyond [local total exchange](../../../../Silmaril/SSA/ThreadLaws/Commute/README.md),
nonlocal fork motion, pool-only determinism and replacement effects
remain research questions. Parallel §9.3 concerns deterministic **view
operations**. Fork-plan decision 31 withholds determinism from thread
generators even with deterministic children. Krishnaswami’s [later
tree examples](../corrections.md#beyond-dc29232) remove creation and
destruction to separate read-only and determinism, and acquisition
and release to separate nonblocking. The [typed lock round trip](../../guides/ssa-outer-soundness.md)
separates all three at once.

## Fairness

The fork plan §§4, 7 proposes a scheduler and a memory condition.
See the [proofs and literature](../../guides/ssa-fair-pools.md).

| Interpretation | Result and limit |
| --- | --- |
| Abstract scheduler | `scheduled_iff` needs finite eligible sets per turn. Enabled-only ageing gives weak fairness in general and exactly strong fairness on blocking source pools (`Path.aged_iff`). Under equivariance `runFair_eq` preserves finite exits and faults. Divergence can be reachable bottom inside one turn or an infinite fair schedule. |
| Stage 8–9 CAS | A reachable retry suffices for possible infinite spinning. Weak scheduling, eventual propagation of stable timestamp lower bounds and `Unblocked` give `FairDiverges.project` to *possible* table divergence. Abstract totality excludes that divergence. Even strong scheduling with newest messages can starve an acquirer (`fork_starvation`). |
| Legal resource transfers | `Owed.eventual` needs a live eligible owner, weak fairness and a natural rank decreasing on owner turns or transfers while pending. Strong acquisition requires publication or a duty whenever still waiting. Weak acquisition needs persistence after publication. Physical probes count as turns even when no resource transfers. |

**Research.** Physical scheduling does not by itself guarantee acquisition.
A transfer theorem with additional contention assumptions, equivalence to
graph fairness, and a treatment of cyclic duties beyond natural ranks remain open.

## Public client

Build with `lake --wfail build +Silmaril.SSA.ContextsComparison.Thms +Silmaril.SSA.ContextsComparison.Reindex.Thms`.
Save the block as `Example.lean` and run `lake env lean Example.lean`.

```lean
module
import Silmaril.SSA.ContextsComparison.Thms
import Silmaril.SSA.ContextsComparison.Reindex.Thms

open SSA SSA.Std SSA.Nom SSA.Ref SSA.ContextsComparison

example : Observed.Represents (L Δ) pre context (L Γ) arg (Obs.obs ⊤ ∅)
    {1} SepAlg.emp (Observed.representative arg) := by
  apply Observed.represents
  change supp (𝔸 := ℤ) ((), (1 : ℤ)) ⊆ {1}
  rw [supp_prod, supp_punit, supp_name, Finset.empty_union]

#check Observed.representative_out arg finish (OuterSoundness.standard typed_finish).1
#check Observed.representative_out arg repeatForever (OuterSoundness.standard typed_repeat).1
#check Observed.Represents.transfer
#print axioms Observed.represents

example : SSA.Ref.ContextHoles.Covers (L Δ) pre id (.reg (L Γ) context initial) := covered
#check not_holed {1}
#check Reindex.exact_cells arg

example (s t : CTm T Δ (.arr .unit) .reg) :
    Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ (regFill s) (regFill t) ↔
      Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) Reindex.cells) ∅ (regFill s) (regFill t) :=
  Reindex.ctxEq_iff (.ofTerm s) (.ofTerm t)

example : ¬ Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) Reindex.cells) ∅
    (regFill finish) (regFill repeatForever) :=
  fun h => Reindex.distinguishes ((Reindex.ctxEq_iff (.ofTerm finish) (.ofTerm repeatForever)).mpr h)

#print axioms Reindex.ctxEq_iff
#check pinned_ctxEq
#check typed_out
#print axioms no_representation
```

[defs]: ../../../../Silmaril/SSA/ContextsComparison/Defs.lean
[api]: ../../../../Silmaril/SSA/ContextsComparison/Thms.lean
[replay]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Replay.lean

For the scheduler refutation, build
`lake --wfail build +Silmaril.SSA.ContextsComparison.Opaque.Thms`
and run this client separately.

```lean
module
import Silmaril.SSA.ContextsComparison.Opaque.Thms

open SSA SSA.Ref SSA.ContextsComparison.Opaque
open scoped SSA.ProdAlg

example : CCtxDer specs effects noLaws (fun _ => True) label (input args)
    (.reg done loop (input [])) := typed_on _ _ _ trivial

example : ContextHoles.Covers label (input args) id (.reg done loop (input [])) :=
  covered

example : closed ((loop.plug (region true false)).den ()) = some {none} :=
  out_loop true false

example : ¬ ∃ Φ, SSA.ContextsComparison.Observed.Represents
    label (input args) loop done () on ∅ red Φ := no_representative ∅

#check one_argument
#check no_typed_representation specs effects noLaws
#print axioms obstruction
#print axioms no_representative
```

For Laws, build the nine additional headers with `lake --wfail build`
and a leading `+` on each module name. This example instantiates the
historical observer with a satisfiable formula.

```lean
module
import Silmaril.SSA.ContextsComparison.Thms
import Silmaril.SSA.ContextsComparison.Laws.Thms
import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.SSA.ContextsComparison.Derived.Thms
import Silmaril.SSA.ContextsComparison.Calculus.Thms
import Silmaril.SSA.ContextsComparison.Feedback.Thms
import Silmaril.SSA.ContextsComparison.Historical.Thms
import Silmaril.SSA.ContextsComparison.Parallel.Thms
import Silmaril.SSA.ContextsComparison.Motion.Thms
import Silmaril.SSA.ContextsComparison.Stores.Thms

open SSA SSA.Nom SSA.SepAlg SSA.ContextsComparison
open scoped ProdAlg

#check Derived.variant
#check Calculus.exists_label
#check Feedback.havoc_variant
#check Feedback.ignores_premise true Fx.none
#check Feedback.give_typed
#check Feedback.simulation_square false

open Feedback in
example : ¬ Ref.CDer (Std.specs ℕ) (Std.eff ℕ) (Std.ax ℕ)
    (.eqLab true empty loop (hv loop) (full Fx.none)) :=
  ignores_not_derivable true Fx.none

#check UpTo.use_lab
#check Stores.dead_store
#check Motion.standard_commute
#check Motion.standard_past
example (v : SSA.Val ℕ) : Motion.NoFree (SSA.Std.mach ℕ) ⟨SSA.Std.SEOp.alloc, v⟩ :=
  Motion.standard_noFree _ (by intro h; cases h)

#check Parallel.tests
#check Parallel.free_havoc
#print axioms Laws.nb_base
local instance : SepAlg (SSA.Part ℕ (Heap ℕ) Unit) :=
  (inferInstance : NomSepAlg ℕ (SSA.Part ℕ (Heap ℕ) Unit)).toSepAlg

#check Parallel.orders_safe (D := {0, 1}) (sem := fun _ : Unit => {emp})
  (by simp) (by simp) (show (0 : ℕ) ≠ 1 from Nat.zero_ne_one)
#check Historical.detach_join (W := SSA.Heap ℕ) (q := ())
  (sem := fun _ => {emp}) (show (0 : ℕ) ≠ 1 from Nat.zero_ne_one) rfl
```

[feedback]: ../../../../Silmaril/SSA/ContextsComparison/Feedback/Thms.lean
[ownership]: ../../../../Silmaril/Proofs/SSA/ContextsComparison/Feedback/Ownership.lean
[embed]: ../../../../Silmaril/SSA/Krishnaswami/Conc/Embed/Thms.lean
[identities]: ../../../../Silmaril/SSA/Krishnaswami/Conc/SameTree/Thms.lean
[calculus]: ../../../../Silmaril/SSA/ContextsComparison/Calculus/Thms.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[heap]: ../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[ghost]: ../../../../Silmaril/SSA/Krishnaswami/Conc/LawAgree/Thms.lean
[names]: ../../../../Silmaril/SSA/ContextsComparison/Laws/Thms.lean
[derived]: ../../../../Silmaril/SSA/ContextsComparison/Derived/Thms.lean
[upto]: ../../../../Silmaril/SSA/ContextsComparison/UpTo/Thms.lean
[history]: ../../../../Silmaril/SSA/ContextsComparison/Historical/Thms.lean
[par]: ../../../../Silmaril/SSA/ContextsComparison/Parallel/Thms.lean
[stores]: ../../../../Silmaril/SSA/ContextsComparison/Stores/Thms.lean

This client derives a dead read and removes a store before a
transformed exit. The latter example uses the receiver itself and
returns through the original stoup.

```lean
module
import Silmaril.SSA.ContextsComparison.Stores.Thms
import Silmaril.SSA.ContextsComparison.Calculus.Thms

open SSA SSA.Ref SSA.Std SSA.ContextsComparison
open scoped SSA.ProdAlg

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr ℕ).parts Γ k}
  {r : CTm (thr ℕ) Γ k .reg} {F : CAssn (thr ℕ) Γ}
  {l : Tm sig .pure Γ (.base .loc)} {ε : (eff ℕ).E Γ}

example (h : CDer (specs ℕ) (eff ℕ) (ax ℕ)
    (.reg .part L r ((liftA (thr ℕ) (ptAny l)).star F) ε)) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg false L (.op SEOp.read l r.wk) r
      ((liftA (thr ℕ) (ptAny l)).star F)) :=
  Stores.dead_read h

example (w : Tm sig .pure Γ (.base .val)) :
    let M := LTyR.arr .unit ((liftA (thr ℕ) (ptAny l).wk).star F.wk) Fx.one
    let j : CTm (thr ℕ) Γ (.arr .unit) .reg := .app .stoup .unit
    let η := Calculus.hv (ptAny l).wk (.stoup : CTm (thr ℕ) Γ (.arr .unit) (.lab (.arr .unit)))
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg true M ((CTm.op SEOp.write (.pair l w) j.wk).ssubst η) (j.ssubst η)
        ((liftA (thr ℕ) (ptAny l)).star F)) :=
  Calculus.dead_up_to w .unit (.stoup .part)
```

[motion]: ../../../../Silmaril/SSA/ContextsComparison/Motion/Thms.lean

Build `+Silmaril.SSA.ContextsComparison.ActionRules.Thms` for the
§4.8 extension. The suffix passes the actual result to the exit.
For allocation, start with one owned cell at `l`. For free, add a
distinct cell at `v`. Only absorption is asserted for free.

```lean
module
import Silmaril.SSA.ContextsComparison.ActionRules.Thms

open SSA SSA.Ref SSA.Std SSA.ContextsComparison
open scoped SSA.ProdAlg

example {Γ : Ctx sig} (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ ((specs ℕ).sp f).G) (l : Tm sig .pure Γ (.base .loc)) (b : Bool) :
    let Q := ptAny (𝔸 := ℕ) l
    let P := (liftA (thr ℕ) Q).star ((liftA (thr ℕ) (((specs ℕ).sp f).preAt v e)).star .emp)
    let L := LTyR.arr (sig.etrg f) (.top : CAssn (thr ℕ) (sig.etrg f :: Γ)) Fx.one
    let r : CTm (thr ℕ) (sig.etrg f :: Γ) (.arr (sig.etrg f)) .reg := .app .stoup (.var .z)
    let t := CTm.op f v (CTm.havoc Q.wk r)
    CDer (specs ℕ) (eff ℕ) (ActionRules.Laws ℕ) (.eqReg b L (CTm.havoc Q t) t P) ∧
      (f ≠ .free → PoolEqAt (CTm.havoc Q (.op f v r)) t P) := by
  intro Q P L r t
  have hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate := by
    intro γ
    rw [show Q = ptAny l from rfl, fam_ptAny_wk]
    exact ptAnyF_determinate _
  have h : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part L.wk r
      ((liftA (thr ℕ) Q.wk).star ((liftA (thr ℕ) (((specs ℕ).sp f).postAt v e)).star .emp)) Fx.one) :=
    SSA.Std.CDer.exit .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial)
  have hr := ActionRules.of_pinned h
  refine ⟨ActionRules.absorb (F := .emp) v e hd hr, fun nf => ?_⟩
  exact (ActionRules.region (ActionRules.exchange (F := .emp) (b := b) v e hd nf hr)).2.2
```

[action]: ../../../../Silmaril/SSA/ContextsComparison/ActionRules/Thms.lean
[schemata]: ../../../../Silmaril/SSA/ContextsComparison/ActionRules/Defs.lean

Build `+Silmaril.SSA.ContextsComparison.FreeGuard.Thms` to compare
exchange and absorption on the same exact cell.

```lean
module
import Silmaril.SSA.ContextsComparison.FreeGuard.Thms

open SSA SSA.Ref SSA.Std SSA.ContextsComparison.FreeGuard

example (b : Bool) :
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b target havocFirst freeFirst input) :=
  not_pinned b

example : PoolEqAt (CTm.havoc footprint freeFirst) freeFirst input :=
  (ContextsComparison.ActionRules.region (repeated true)).2.2

#print axioms separated
```

[free]: ../../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean
