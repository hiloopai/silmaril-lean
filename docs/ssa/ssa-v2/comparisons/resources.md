# Owned heaps and sequential ghost operations

**[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Section numbers below refer to his files in `notes/`. Links under
`Krishnaswami` lead to the public port. The other links give new Silmaril
proofs or counterexamples. The two models have different observations.
See [transformers](transformers.md) for the earlier powerset calculus.

## A commutative state monad over heaps

| `heap-monad.md` | Checked scope |
|---|---|
| §§1–3. Disjoint union, separating implication, restriction | [HeapSlice](../../../../../Silmaril/SSA/HeapSlice/README.md) includes names in stored values in `supp_eq`. Domain disjointness determines the tensor. `adjunction` proves closure. `heap_no_fiberwise_star` rules out a binary truth-value operation for separation given a key. Least support and fresh representatives use infinite atoms. |
| §§4–5. Order of evaluation | [HeapLocal](../../ssa-heap-local.md) checks representative independence, monad laws and separating strength for both total and partial computations. `commutative` is local. `wp_iff`, `separate`, `realises_extend` and `realiseK_comp` concern extensions of the given footprint, with a realizing continuation at each argument. The global identity here tests the footprint. |
| §6. Proposed extensions | [Algebras and iteration](../../ssa-heap-local.md), [filtered colimits](../../ssa-heap-accessible.md) and [structural EEC†](../../ssa-higher-eec.md) establish separating closure, finitarity in universe zero, and iteration for the partial model. A common bottom collapses faults, divergence and blocking. General total iteration, total Cartesian strength and the proposed pointwise PER tensor have counterexamples. A context containing linear resources alongside duplicable values remains a research question. |

## λ_lab with assertions

Base = `lab-assertions.md`, theory = `lab-assertions-theory.md`, proofs =
`lab-assertions-proof.md`. Theory §0.2 records Krishnaswami's changes.
In this model a fault masks the outcome set. Otherwise it records restricted
returns and possible divergence. Blocking can give the empty set.
`AgreeReg` compares these observations in every **fixed** frame.
`EqReg` also requires both endpoint triples. `Ref.Der` is a proof in
the calculus. Import [ResourceLaws.Thms][api] for the new
`SSA.ResourceLaws` results.

| Source claim | Evidence and limits |
|---|---|
| Theory §5.1 (M7). Logical tests detect splitting and uniqueness. | [Logic][logic] proves `determinate_iff` and `precise_meet` by testing singletons. `determinate_ex` separates precision of the existential part from functionality of the witness. `sexact_iff`, `box_iff`, `wf_tests`, `room_wand`, `available_iff` and `fresh_exists` use semantic tests. The order is pure and supported. The last theorem treats one new name. |
| Base §3.8, theory §5.2. Exhale removes, observe retains, inhale adds, new binds. | [Steps][step] and [triples][triples] give the four framed triples. `exhaleSet_eq`, `observeSet_eq` and `newSet_eq` give singleton success with determinacy, functionality and fresh names respectively. Exhale and observe fault on an empty set. Inhale can block. [Total rules][total] use W2 to move a compatible part away from forbidden names. |
| Theory §§0.2, 5.2–3. A ghost cannot invent free names. | `inhaleSet_supp` and `private_pointer` exclude a free pointer even when the cell predicate accepts it. [Equal][equal], [GhostLaws][laws] and [GhostComm][comm] prove congruence, observation, weakening, both cancellations, absorption, like-step exchanges and the five exchanges with new. Equal assertion extensions give equal families. Ordinary inhale/exhale cancellation requires availability and precision at each witness. Exhale/inhale cancellation uses strict exactness. `AgreeReg.newInhale` uses surjectivity of the name embedding. |
| Base §§3.8, 4.8. Fresh inhale and refill in the calculus. | [Derivation][der] gives `derive_new_inhale` from one continuation typing on **all** arguments. [Write][write] derives a total fresh-cell program and a total refill before a typed continuation. `cell_room` suffices even though the address may be occupied on unrelated inputs. The later [thread rules](../concurrent.md#judgements) omit these total constructors. A fresh-only continuation typing does not in general type an inhale. |
| Theory §5.3. Endpoint triples alone do not justify havoc. | [Balance.counterexample][neg] uses an integer separation algebra. Two refills of the imprecise part {0, 1} can increase the balance by two. One cannot. Both triples hold with every frame. This also refutes absorption with identical parts. With precision, `havoc_typed`, `havoc_cong` and `havoc_idem` construct base derivations. |
| Theory §§5.4, 8.4. When can a refill block or be discarded? | [Refill][refill] proves `inhale_iff` (a compatible witness exists) and `room_iff` (at every remainder). The removed part witnesses room for havoc. `cancel_at` needs room only at the actual remainder. `discard_refill` erases the middle inhale and following exhale if the refill entails the second removed predicate, both removed predicates are precise and the first removal makes room. This is a semantic law with arbitrary supported tail. |
| Base §§4.7–8, theory §5.4. Heap equations. | [Specs][specs] validates the contracts. [HeapAlong][along] covers the six heap rewrites, read/observe, allocation/new, free/exhale, write/havoc and havoc/free. `write_refill` and `havoc_write` cover every payload in fixed frames. [RuleCorrespondence](rules.md) recovers read, same-value write and allocation/free using ghost equations. See [refilling vacated space](#a-sound-rule-for-refilling-vacated-space) for the remaining three. |
| Theory §0.2 item 4. Freeing unrelated space can change a precise refill. | [`LocalOutcomes.havoc_free`][free] compares one exit with two. [SpawnLaws.Havoc](../../../../../Silmaril/SSA/SpawnLaws/Havoc/Thms.lean) checks precision and the typed example. This differs from absorbing a havoc by freeing the **same** cell. [Heap interference](../../ssa-heap-interference.md) refutes exhale/inhale, write/refill and havoc/write at the concurrent pool observation, since another thread can take the released cell. |

### I5 for one call

Theory §§0.5 and 5.4 distinguish exact framing (I9), freeing
space and binding names. The two sequential equations are
signature conditions. [Rules][rules] proves them under the
following sufficient hypotheses.

* The precise part and the action precondition must be owned
  separately. The specification is valid. `step_local_iff` identifies
  I9 at a successful primitive input with `LocalAt`. `past_local`
  and `exchange_local` need this only at the given call and contract
  arguments. `past_op` and `exchange_op` use signature-wide I9.
* With equivariance, no invention and W1, `exchange_local` moves
  a single havoc across a call that reflects compatibility
  (`ReflectsFit`). `standard_exchange` applies to read, write,
  allocation and choice. With W2, `past_local` drops the first
  havoc and **retains the second**, even when the action frees.
  `typed_agreement` gives `EqReg` from either endpoint triple.
* [`standard_unbound` and `allocates`][names] verify the separate
  name clauses of I5 and I7. Exactly the nonfresh standard actions
  have only outcomes representable with empty binders.
  `freshness_independent` drops the allocation flag, keeping the
  same machine, valid contracts and I9. Allocation still binds
  its result. Thus those hypotheses alone do not certify an
  arbitrary signature's flags.

The threaded [motion laws][motion] allow frames to change. Their
`standard_commute` (excluding free) and `standard_past` require
determinate removal, an independent action precondition and both
threaded validities. They give typed and pool equality with an arbitrary
suffix. The abstract laws require locality and nonempty responses on
defined steps. Exchange also uses `NoFree`, absorption uses W2.
The [pinned derivations](havoc-derivations.md) give the syntactic cases.

### Which hypotheses matter?

Import [GhostWitnesses.Thms][witnesses]. The following new theorems
in `SSA.GhostWitnesses` test the changes in theory §0.2, items 1 and 5.

| Claim | Test |
|---|---|
| §3.5. Unrestricted inhale breaks congruence for sequencing. | [Old][old] isolates two actions on heaps over ℕ. The machine is equivariant but can invent a free name. `discard_eq` holds on every framed input. `bind_fails` separates the prefixes at the empty heap after a location-valued inhale of emp. It can return the discarded private name. `new_ne_inhale` and `exchange_fails` also distinguish the two orders or operations. This is a variant using new in place of allocation and free. |
| §5.3. Congruence for exhale or observe and elimination of observe need witness control. | [Choice][choice] has two witnesses of emp. `premise` equates the two tails at the selected witness, with arbitrary additional preconditions. `endpoints` gives the framed triples. `not_congr` and `not_observe` detect the other witness. |
| §5.3. Two exhalations cannot in general exchange. | [Order][order] removes a cell storing a pointer and asks emp for a location. `endpoints` has the exact empty post in either order. `not_exchange` detects a free pointer only in the witness-first order. Together with the balance example these tests cover all six failures listed in §5.3. |
| §§5.2, 8.4. Which paths block? | [`blocked_iff`][blocking] checks every possible remainder after unit exhale. `room_nonblocking` characterizes absence of blocking by room under equivariance and W2. Thus `havoc_never_blocked` needs no precision. A missing part faults. Neither this test nor the coarse effect certifies safety or progress of a subsequent continuation. |

The current-machine counterexamples refute **preservation of validity**
if a premise is dropped. The typings in these tests are semantic triples.

### Several fresh locations

Theory §§5.1–3 quantifies over a vector. The pinned base rules for
fresh inhale and its cancellation bind one name. Import
[`Silmaril.SSA.FreshRefill.Thms`][vector] for new semantic proofs at
every finite arity in `SSA.FreshRefill`. The expansion uses ordinary
`RTm.new` binders. It adds no rule to `Ref.Der`.

* [`behavior`][behavior] computes faults, divergence, blocking and
  restricted exits at **any** ordered tuple of distinct atoms fresh
  for the environment and whole state. It uses infinite atoms,
  equivariance, no invention and W1. No hypothesis on the suffix.
* With W2, [`available_exists`, `available_iff` and `total`][vector-total]
  identify fresh availability with the existence of a compatible
  witness at one such tuple per input, and with nonblocking of the
  prefix. Total validity needs the continuation typing under the
  accumulated freshness tests. Arity zero gives `Avail`, one gives
  `AvailNu`.
* [`cancel`][vector-cancel] eliminates the whole prefix if the added
  part is precise at each witness and removed immediately. The tail
  cannot use the names or witness. [Two-name client][vector-client]
  puts one private pointer in a cell at the other address.

## M9 and the rule for loops

In base §4.9 and theory/proofs §5.5 the premise resets the **recursive
exit** of the body and compares entry with and without a reset. The
conclusion removes an entry reset from the **original loop**.

* [Semantic theorem](../../../../../Silmaril/SSA/FixIgnores/Thms.lean).
  `fix_ignores_det` checks the deterministic argument.
  `fix_ignores` permits nondeterministic rounds. `entry_nb` is a
  behavioral fact. `havoc_effect_not_nb` explains why the effect
  computed compositionally cannot certify it.
* [ResetReflection](reset-reflection.md). Given the printed semantic
  premise, either partial loop typing suffices for semantic equality.
  Dropping both is unsound. A silent loop admits a direct derivation
  under the empty equation table.
* [Base derivations][loop]. `hv_typed` uses the argument-context
  typing. `hv_of_typed` constructs it for name-free arguments and
  substitution-compatible effects. With these same restrictions,
  `fix_sim` uses the original effect test, `fix_decreasing` uses a
  pure well-founded variant on the original round, and `fix_prefix`
  unfolds a body that starts with the reset. The latter two state
  the required cut typings explicitly.
* [Related base rules][reset]. `derive_label_use` applies an equation
  modulo a reset when the supplied continuation absorbs the reset.
  `ignores_weaken` needs argument-context typings of the label and its
  reset. `jump_ignores` uses a precise part fixed before the jump.
  See the [rule comparison](rules.md) for the separate heap schemas.
* [Two-round heap client][cell]. `cell_premise` and `cell_loop`
  derive both equations with the original rules for **any** signature
  equation table. Resetting the cell makes the body nondeterministic.

### Derive M9 by removing the part

[ResetSimulation](reset-simulation.md) moves the loop header to the
remainder `P`. **Exhale alone** changes the invariant from `P ∗ Q` to
`P`. The proof uses `Ref.Der.fixSim` even when the original loop is
nondeterministic and the second loop lacks a nonblocking effect.
Its `available_cancel` permits name-free arguments and globally
available precise parts. A fixed mutable cell is unavailable beside
some frames.

Import [`Silmaril.SSA.AddressSimulation.Thms`][simulation] for
extensions using the same terms and simulator. Names below are in
`SSA.AddressSimulation`.

All four variants below use the original handler and body typings
and the printed round equation. The general results use precision,
substitution of effects, determinism of exhale followed by a jump,
and a derivation that removal absorbs a preceding reset.

| Which typings are available? | Derivation |
|---|---|
| Both terms in the premise and the reset loop have partial typings as in base §4.1. | [`fix_endpoints`][endpoints] permits **all base rules** and arbitrary names in the argument. For a single mutable cell, [`address_endpoints`][endpoints] discharges all the general assumptions in [`baseSpecs`][heaprules] with `HeapTypicality.effects`. |
| Name-free argument and one typing of the body with reset on its back edge. | [`fix_nameFree`][endpoints] constructs the other endpoint typings. [`fix_remove`][remove] also types the body with removal on the back edge. [`back_types`, `fix_scoped_cell`][cut] use a scoped body and structural effect laws. |
| Neither original typing uses `replace` or `roInv`. | [`fix_transport`][transport] constructs the endpoint typings under the structural effect laws. [`fix_address`][transport] specializes to the mutable cell. The equation premise may use every rule. |
| Only the two free schemas are registered. | [`free_absorbs`][erase] supplies the local premise of `fix_endpoints` for `ResetSimulation.Cell.signature`. [`fix_address_free`][transport] constructs the endpoints under the same two rule exclusions. |

The [endpoint proof][endpoint-proof] puts the original body and the
simulator under identity stoup lets. Substitution in `fixSim` now
produces explicit compositions. Associativity and β reduce the two
local ghost steps before substituting the original loop. The body and
handler never need to cross a value binder. The [client][spin] takes a
location argument and checks a live, divergent loop.

### Where the original rules stop

**Defined M9 fails as a uniform derivation rule.** In the
[two-color token model](reset-separation.md),
`SSA.ResetSeparation.counterexample` supplies precision, the printed
premise, both loop typings, semantic validity and underivability of
the conclusion. All five programs type-check with an empty equation
table. The premise uses **one** independently validated loop-free
signature equation. The auxiliary clock tests all base derivations.
It changes the ghost transitions and cannot refute nominal validity.

The [local separation](../../../../../Silmaril/SSA/RefillCalculus/Separation/Thms.lean)
locates the missing step in the proof above. Under equivariance,
no invention, W1 and W2, [`absorption_valid`][valid] proves that
resetting a precise part before removing it has the same outcomes as
removal alone. A derivation for the token would give M9 by
`fix_endpoints`. Hence `not_removal` excludes that derivation in the
one-equation signature, and `not_removal_bare` excludes it even with
an empty table. `removal_extended` and `loop_extended` derive the
two conclusions in the respective refill extensions below.

**Limit.** This does not establish the M9 premise with the bare
token signature. It leaves M9 admissibility in the fixed standard
heap `Std.specs` open. The addressed-cell proof uses two validated
schemas absent from the empty `Std.specs.ax`.

### A sound rule for refilling vacated space

Base §4.8 asks for a law behind three heap optimizations and three
reset equations. Theory §8.4 leaves its formulation open. Import
[`Silmaril.SSA.RefillCalculus.Thms`][rc] for a **proposed extension**
in `SSA.RefillCalculus`. No modification of the original syntax,
rules or signatures is required to use the separate equation table.

The common step is `put Q (take R r)`, with unused unit witnesses,
`Q ⊆ R` and precise `R`. It has the outcomes of `r` whenever one
`Q` part fits beside the actual whole heap. A pair of rules identifies
when this compatibility holds in every frame.

| Context kept on both sides of the equation | Condition |
|---|---|
| [`Schema.vacated`][rc-def] removes `P` first. | Own a precise `P` part. Every remainder compatible with `P` admits a `Q` part. |
| [`Schema.generated`][rc-def] binds a finite vector of names first. | Fresh availability of `Q`. The tail may use **all** the names, including the allocated key. |

[`room_iff_discard`, `available_iff_discard`][sharp] prove necessity
as well as sufficiency by testing a unit exit on `P` and on emp
respectively, with all frames. A particular tail might hide blocking.

* [`agrees`, `valid`, `sound`, `lift`][rc-core]. Under equivariance,
  no invention, W1 and W2, the shorter program's partial contract
  suffices. `extend Sg` preserves old derivations and soundness for
  every model validating the original contracts and equations.
* [`heap_sound`][rc-heap] validates a [small signature][small] with
  only allocation/new, write/refill and free/exhale plus the two
  forms above. [`write_havoc`, `havoc_write`, `havoc_free`,
  `write_write`, `write_free`, `alloc_write`][opt] are **derivations**
  from a continuation contract at the indicated footprint and frame.
  The latter five use substitution of effects. [Clients][rc-test]
  return the allocated location with an external payload and check
  the original two-write syntax.
* [`removal_absorbs`, `fix_ignores`][rc-loop]. The vacated form alone
  supplies the missing local equation for **every** precise predicate.
  The handler, body, premise, endpoint typings and effects are as in
  `fix_endpoints`. They use the original signature. The conclusion
  uses `extend Sg`. No additional primitive or loop equation is assumed.

[Typed client](../../../../../Silmaril/SSA/ResourceLaws/Tests.lean) ·
[Witness tests](../../../../../Silmaril/SSA/GhostWitnesses/Tests.lean)

```sh
make check CHECK_TARGETS="+Silmaril.SSA.ResourceLaws.Thms +Silmaril.SSA.ResourceLaws.Tests"
lake env leanchecker --fresh Silmaril.SSA.ResourceLaws.Thms
make check CHECK_TARGETS="+Silmaril.SSA.GhostWitnesses.Thms +Silmaril.SSA.GhostWitnesses.Tests"
lake env leanchecker --fresh Silmaril.SSA.GhostWitnesses.Thms
make check CHECK_TARGETS="+Silmaril.SSA.FreshRefill.Thms +Silmaril.SSA.FreshRefill.Tests"
lake env leanchecker --fresh Silmaril.SSA.FreshRefill.Thms
make check CHECK_TARGETS="+Silmaril.SSA.AddressSimulation.Thms +Silmaril.SSA.AddressSimulation.Tests"
lake env leanchecker --fresh Silmaril.SSA.AddressSimulation.Thms
make check CHECK_TARGETS="+Silmaril.SSA.RefillCalculus.Thms +Silmaril.SSA.RefillCalculus.Tests"
lake env leanchecker --fresh Silmaril.SSA.RefillCalculus.Thms
```

[api]: ../../../../../Silmaril/SSA/ResourceLaws/Thms.lean
[logic]: ../../../../../Silmaril/SSA/ResourceLaws/Logic/Thms.lean
[der]: ../../../../../Silmaril/SSA/ResourceLaws/Derivation/Thms.lean
[write]: ../../../../../Silmaril/SSA/ResourceLaws/Write/Thms.lean
[neg]: ../../../../../Silmaril/SSA/ResourceLaws/Precision/Thms.lean
[loop]: ../../../../../Silmaril/SSA/ResourceLaws/Loop/Thms.lean
[cell]: ../../../../../Silmaril/SSA/ResourceLaws/Cell/Thms.lean
[refill]: ../../../../../Silmaril/SSA/ResourceLaws/Refill/Thms.lean
[names]: ../../../../../Silmaril/SSA/ResourceLaws/Names/Thms.lean
[rules]: ../../../../../Silmaril/SSA/ResourceLaws/Rules/Thms.lean
[step]: ../../../../../Silmaril/SSA/Krishnaswami/Ghost/Step/Defs.lean
[triples]: ../../../../../Silmaril/SSA/Krishnaswami/Ghost/Triples/Thms.lean
[total]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/RulesTotal/Thms.lean
[equal]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Equal/Thms.lean
[laws]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/GhostLaws/Thms.lean
[comm]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/GhostComm/Thms.lean
[specs]: ../../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Thms.lean
[along]: ../../../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Thms.lean
[free]: ../../../../../Silmaril/SSA/LocalOutcomes/Examples/Thms.lean
[witnesses]: ../../../../../Silmaril/SSA/GhostWitnesses/Thms.lean
[old]: ../../../../../Silmaril/SSA/GhostWitnesses/Old/Thms.lean
[choice]: ../../../../../Silmaril/SSA/GhostWitnesses/Choice/Thms.lean
[order]: ../../../../../Silmaril/SSA/GhostWitnesses/Order/Thms.lean
[blocking]: ../../../../../Silmaril/SSA/GhostWitnesses/Blocking/Thms.lean
[motion]: ../../../../../Silmaril/SSA/ContextsComparison/Motion/Thms.lean
[reset]: ../../../../../Silmaril/SSA/RuleCorrespondence/Reset.lean
[vector]: ../../../../../Silmaril/SSA/FreshRefill/Thms.lean
[behavior]: ../../../../../Silmaril/SSA/FreshRefill/Run/Thms.lean
[vector-total]: ../../../../../Silmaril/SSA/FreshRefill/Total/Thms.lean
[vector-cancel]: ../../../../../Silmaril/SSA/FreshRefill/Cancel/Thms.lean
[vector-client]: ../../../../../Silmaril/SSA/FreshRefill/Tests.lean
[endpoints]: ../../../../../Silmaril/SSA/AddressSimulation/Endpoints/Thms.lean
[endpoint-proof]: ../../../../../Silmaril/Proofs/SSA/AddressSimulation/Endpoints.lean
[simulation]: ../../../../../Silmaril/SSA/AddressSimulation/Thms.lean
[remove]: ../../../../../Silmaril/SSA/AddressSimulation/Loop/Thms.lean
[cut]: ../../../../../Silmaril/SSA/AddressSimulation/Cut/Thms.lean
[transport]: ../../../../../Silmaril/SSA/AddressSimulation/Transport/Thms.lean
[heaprules]: ../../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[erase]: ../../../../../Silmaril/SSA/AddressSimulation/Cell/Thms.lean
[spin]: ../../../../../Silmaril/SSA/AddressSimulation/Tests.lean
[valid]: ../../../../../Silmaril/SSA/AddressSimulation/Validity/Thms.lean
[rc]: ../../../../../Silmaril/SSA/RefillCalculus/Thms.lean
[rc-def]: ../../../../../Silmaril/SSA/RefillCalculus/Defs.lean
[sharp]: ../../../../../Silmaril/SSA/RefillCalculus/Necessity/Thms.lean
[rc-core]: ../../../../../Silmaril/SSA/RefillCalculus/Core/Thms.lean
[rc-heap]: ../../../../../Silmaril/SSA/RefillCalculus/Heap/Thms.lean
[small]: ../../../../../Silmaril/SSA/RefillCalculus/Heap/Defs.lean
[opt]: ../../../../../Silmaril/SSA/RefillCalculus/Optimize/Thms.lean
[rc-test]: ../../../../../Silmaril/SSA/RefillCalculus/Tests.lean
[rc-loop]: ../../../../../Silmaril/SSA/RefillCalculus/Loop/Thms.lean
