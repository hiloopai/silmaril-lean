# Concurrent typing, equations and soundness

**[Neel Krishnaswami][notice]** wrote *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. This supplement compares
`notes/concurrent/{syntax,proofs-syntax,equations,proofs-laws}.md`
with his [pinned calculus][port]. The proofs in [`SSA.LawsAudit`][api] and
[`SSA.FiniteFeedback`][feedback] are new Silmaril work. The [rule comparison][rules] and
[release decisions][release] cover the constructor lists and separate
work on substitution, preservation of typing and sequencing.

**The standard equations have a sound interpretation at both flags.**
Some informal consequences about freshness, effects and ownership fail.
Three different tests matter here. `CDer` proves a judgment in the
calculus. `TEqAt` compares the typed behaviour at successive thread
nodes. `PoolEqAt` compares what an open pool shows to its environment.
The last test can identify programs with different possibilities of deadlock.

## Syntax §§1–3 and proofs of syntax

Passage | Evidence and qualifications
---|---
Opening examples, §§1.1–2, S1 | `Examples.read` and `fork_write_join` derive the displayed contracts in both modes without equality-based effects. The child has level zero. Shape is intrinsic. [Erasure](../concurrent.md#judgements) can fail on a thread former or a live ghost variable. The generic signature need not include the standard heap. [Pure tests][names] of one name into name-free data are constant, including numeric tests. Binary tests depend only on equality. There is no equivariant strict order or closed name on the infinite set of atoms. This does not prohibit copying names.
§§1.3–5, 3.1–4 | [Logical tests](../comparisons/resources.md#λ_lab-with-assertions) use finitely supported predicates. Determinacy combines precision of the existential footprint with functionality. Strict exactness implies precision. On finite heaps an upward-closed strictly exact predicate must be **empty** (`Cell.exact_upward_empty`). Entailment and effect order are model premises. The signature types supply the witnesses. Arbitrary logical sorts and the richer effect languages are design parameters.
§3.4, §4.3 | [`Labels.meet_iff`][labels] gives the greatest lower bound exactly when every corresponding arrow grade agrees. With different grades **at least one** projection fails. Even into a false domain, `bottom_iff` requires the grade inequality. The proposed F9 reading conflicts with unconditional predicate weakening. [Revised F9](../comparisons/rules.md#common-language-and-assumptions) changes the premise. Equation regrading by `CDer.effReg/effLab` is independent of subtyping.
§§1.6, 3.11–12, S5, S14 | [Token laws][tokens] prove exclusivity of handles and obligations, formula identity and the unit bound on compatible shares, and splitting with at most one held share. [Imprecise release](../comparisons/traces.md#segments-and-typed-equality) can defeat typed reflexivity outside fitting pools. **Exclusivity does not force consumption.** `keep_total` returns a fresh thread id with its handle in the post, without join or detach. `keep_exits` witnesses a scheduler exit beside any heap. [Spawn and parallel composition][derived] use an empty child post for detach and the level test for total join. Join delivers resources without a return value.
S3, S5–6, S10 | [The threaded rules][rules] form one positive inductive family. Substitution and elimination of frame require the respective closures of signature laws. Generation excludes read-only invariance and equality-based effects and retains the disjunction/existential tree. The child has its own stoup. Framing two obligation tokens makes the input impossible.
S8–9, S11–12 | [Lifting, reflection and erasure](../concurrent.md#judgements) have different counterexamples. For S8 use [one total standard typing](../../ssa-heap-total.md) at either flag. [Partial inner lifting fails](../../ssa-heap-exchanges.md) even with exchanges. S11 is T4. Successful erasure alone cannot remove a blocking ghost.

### Ghost operations and totality, §§3.8–10

* [Weakest preconditions][ghost]. For partial framed triples with W1 and
  finitely supported posts, `admitted` transfers the [base tests](base.md)
  to the concurrent machine. `exhale_iff` tests the remainder of each
  split. `observe_iff` tests the original heap. Both require existence.
  **One inhabited input** forces global determinacy or functionality
  respectively. At an empty precondition neither is required.
  **The ordinary inhale wand is sufficient but too strong.**
  `inhale_iff` tests extensions whose private names avoid the input and
  a support of the post. In `wand_not_necessary` a fresh location can
  avoid a specified name even though the wand tests that very name.
* [Allocation][cell]. Inhaling a location with a cell containing `v`
  has exactly the allocation step set at heap `w` iff every name in
  `v` is already a key of `w`. Otherwise it can also return a name
  from `v` publicly. The §4.8 equation with a separate `new` stands.
* [Variants][count]. The unbounded initial inhale followed by a pure
  countdown terminates beside every frame but has no decreasing natural
  rank even on one heap. `BaseObservations.Countdown.deterministic_variant`
  suffices when the back-edge relation is well-founded with at most one
  successor per entry.
* [Interference][refill]. The disjunctive competitor in §3.10 is
  available everywhere and totally typed. Between removal and
  replacement it can take the named cell and return. The parent's
  next inhale then blocks. This is a two-thread run. The proposed
  total refill typing of the parent is absent from `CDer`. The example
  does not refute totality for a private fresh allocation.

## Equations §4 and proofs of laws

* **§§4.0–6, L4.** [Value laws, structural rules and congruences][laws]
  distinguish tree identities from comparisons requiring validity.
  [`CCtxDer.cong_cDer`][ctx] retains the flag under a typed one-hole
  context with substitution-closed laws. Unfolding, naturality and
  diagonal hold by tree identity. Uniqueness needs a decreasing variant.
  [`Variant.simulate_let`][variant] derives simulation from the square,
  partial typings and equivariant well-founded decrease in the first body.
  `simulate` uses typed substituted endpoints for the contracted square
  and conclusion. Neither assumes totality of the mediator.
* **§4.1, side conditions.** Both endpoint triples can hold on the
  unrestricted ghost machine. [`Ambiguous`][amb] refutes unguarded
  observation, exhale congruence and exhale exchange. Exhaling emp
  with an unconstrained location witness can reply publicly exactly
  with a name in the heap's support. Removing the last cell first can
  hide its key. `rejected` shows why these examples cannot run on the
  restricted machine. [An integer resource][balance] refutes imprecise
  havoc idempotence.
* **§§4.7–9, L1.** [Heap and ghost laws][laws] retain the side conditions
  even when endpoint validity is known. [`Recovery`][recovery] derives
  known read from read/observe and allocation/free from the two ghost
  representations, without assuming the target laws. [`Peak.cancel`][peak]
  validates cancellation with any finite vector of fresh names, a
  precise part per witness and fresh availability on the whole state.
  It needs valid endpoints, W1–2, local equivariant actions, no invention
  and precise locks. The pinned cancellation constructors cover zero or
  one name. [Havoc exchange and absorption][havoc] have distinct guards
  and distinct derivability results in the smaller signature.
* **§§4.9–11, L3–4.** [Derived rules][laws] cover read forwarding,
  write-back, dead code, branch selection, label extensionality, meet,
  existential and use up to a reset absorbed by the receiver.
  Dead-store elimination tests every possible content.
  [`Branch.havoc_case`][branch] derives distribution into both arms at
  either flag from branch typings, determinate removal and substitution
  closure. Read-only duplication and exchange use unit exits. Discard
  also needs totality. The [determinism extension][det] uses typed
  refinement, nonblocking on both sides and totality and determinism
  on the right. The annotation `det` alone need not imply `nb`.
* **§§4.12–13, L2.** [All 15 typed instances](../concurrent.md#thread-laws)
  include seven detach exchanges. Raw fork/join fails for unscoped child
  returns. Fork motion uses total local prefixes, and local commutation
  also needs a representable precise child input. Reversing two acquires
  would require opposite strict level tests (`Tokens.incompatible_orders`).
  [The two-lock scheduler example](../../../ssa-deadlock-outcomes.md)
  distinguishes possible deadlock. [Negative equations](../concurrent.md#failed-and-deferred-equations)
  cover temporary loss of ownership, shared locks, thread ids and
  diverging local prefixes.
* **T1, T1′, T2–5.** [Standard soundness and adequacy](../concurrent.md#adequacy)
  include both flags and both modes. The rule for transferring
  effects requires an inner equation. Closed total safety with restored obligations
  excludes faults, blocking and divergence. Partial `nb` ensures
  nonempty outcomes but permits some blocked runs. `det` gives a
  singleton, possibly divergence. `ro` preserves the heap on return.
  Thread nodes are **unreachable** under the last two promises.
  `Examples.dead_arm` permits arbitrary thread syntax in an untaken
  branch even with a total unit-grade typing.

### §4.14. Finite exits under simulation

**The exits agree without a variant.** [`FiniteFeedback.standard`][feedback]
takes the §4.6 typings in the standard heap and a derivation of the
substituted square at either flag. It retains the total, possibly
effectful mediator `h` **before the second loop**. Neither of the
determinism/nonblocking alternatives is needed for this conclusion.

* [`ExitsAt`][exits] compares [`Pool.Ends`][ends], the observation
  `E(e)` of `notes/concurrent/model.md` §5.10. At every input in the
  first invariant and every fitting start beside a named environment,
  both sides can reach exactly the same pairs of final pool and
  environment state. All threads must have finished. The table,
  outbox and remaining resources agree. The environment can move,
  take a return and interact with children or shared locks.
* `exits` and `exits_let` take partial safety of the base, both bodies
  and `h`, and the **full one-round pool equation** at the invariant.
  The model assumes W1 and equivariant, local actions that invent no
  names. No bound on the mediator, name retention or preservation of
  available resources is required.
* [`unroll_square`][unroll] moves `h` across any finite number of
  rounds, keeping the common exit code. In the forward proof, append
  `h` followed by the second loop beyond the first run’s cutoff.
  In reverse, [`cut_after_prefix`][splice] cuts the second loop after
  `h`, with divergence on exhaustion. Moving `h` back leaves
  `h; ⊥` at the cutoff. Its thread can neither return nor stop.
  [`ends_replace`][splice] therefore restores the first loop without
  losing the exit.

The cutoff can depend on the finite run. The theorem does not fix the
matching schedule or the final set of known names. **Finite coverage
(`Covers`) can differ.** In the [exhale example](../comparisons/contexts.md#scope-of-414)
neither loop exits, yet an environment can reclaim the cell on only one
side. The theorem makes no claim about `DivAt` or `Infs`.

### Limits of the comparison

The [threaded feedback counterexamples](../comparisons/contexts.md#scope-of-414)
supersede the deterministic fix-ignores claim and unrestricted simulation.
The variant repair is separate from pure uniformity as a tree identity.
§4.11 defines refinement by ghost choice. A general equivalence with
open-pool order and a one-way simulation rule are left for investigation
there. §4.14's broader independence, nonlocal fork motion and
replacement effect predicates are proposals. See the [release checklist][release]
for partial outer S8, pool-only determinism and other outstanding tests.
This supplement supplies no elimination of the vector law in the smaller
syntax or general independence proof for every side condition.

## Reproduce

Run `lake --wfail build +Silmaril.SSA.LawsAudit.Thms`, save this as
`Client.lean` and run `lake env lean -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.LawsAudit.Thms

open SSA SSA.LawsAudit

example (w : Heap ℕ) :
    (Std.mach ℕ).step ⟨Std.SEOp.alloc, .num 0⟩ w =
      some (inhaleSet (Cell.atResult (.num 0)) w) := by
  apply (Cell.alloc_iff _ _).mpr
  rw [Val.supp_num]
  exact Finset.empty_subset _

example : (Refill.eitherCell ℕ).Avail := Refill.available
#check @Ambiguous.exchange
#check @Tokens.keep_total
#check @Variant.simulate_let
#print axioms Ghost.wand_not_necessary
#print axioms Peak.cancel
```

For §4.14, build both public headers and run the following as
`Feedback.lean`. It applies the result to the exhale counterexample.

```sh
lake --wfail build +Silmaril.SSA.FiniteFeedback.Thms +Silmaril.SSA.ContextsComparison.Feedback.Thms
lake env lean -DwarningAsError=true Feedback.lean
```

```lean
module
import Silmaril.SSA.FiniteFeedback.Thms
import Silmaril.SSA.ContextsComparison.Feedback.Thms

open SSA SSA.Ref SSA.ContextsComparison.Feedback

example (b : Bool) :
    FiniteFeedback.ExitsAt loop (give.ssubst loop) (full Fx.detNb) ∧
    ¬ CEqLab (Std.poolEq ℕ) empty loop (give.ssubst loop) (full Fx.detNb) := by
  refine ⟨?_, simulation_fails _⟩
  exact FiniteFeedback.standard (K := empty) (J' := empty)
    (ε := Fx.one) (ε' := Fx.one) (εh := Fx.detNb) (.stoup .part)
    (body_typed (full Fx.one) .part) (body_typed empty .part)
    give_typed (simulation_square b)

#print axioms FiniteFeedback.exits
#print axioms FiniteFeedback.standard
```

[feedback]: ../../../../../Silmaril/SSA/FiniteFeedback/Thms.lean
[exits]: ../../../../../Silmaril/SSA/FiniteFeedback/Defs.lean
[ends]: ../../../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[unroll]: ../../../../../Silmaril/SSA/FiniteFeedback/Unroll/Thms.lean
[splice]: ../../../../../Silmaril/SSA/FiniteFeedback/Splice/Thms.lean
[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[api]: ../../../../../Silmaril/SSA/LawsAudit/Thms.lean
[rules]: ../comparisons/rules.md#threaded-judgements
[release]: ../release.md#release-checklist
[names]: ../../../../../Silmaril/SSA/BaseObservations/Names/Thms.lean
[amb]: ../../../../../Silmaril/SSA/LawsAudit/Ambiguous/Thms.lean
[balance]: ../../../../../Silmaril/SSA/ResourceLaws/Precision/Thms.lean
[labels]: ../../../../../Silmaril/SSA/LawsAudit/Labels/Thms.lean
[tokens]: ../../../../../Silmaril/SSA/LawsAudit/Tokens/Thms.lean
[derived]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/MetaDerived/Thms.lean
[ghost]: ../../../../../Silmaril/SSA/LawsAudit/Ghost/Thms.lean
[cell]: ../../../../../Silmaril/SSA/LawsAudit/Cell/Thms.lean
[count]: ../../../../../Silmaril/SSA/BaseObservations/Countdown/Thms.lean
[refill]: ../../../../../Silmaril/SSA/LawsAudit/Refill/Thms.lean
[laws]: ../comparisons/contexts.md#laws
[ctx]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/CtxTy/Thms.lean
[variant]: ../../../../../Silmaril/SSA/LawsAudit/Variant/Thms.lean
[recovery]: ../../../../../Silmaril/SSA/LawsAudit/Recovery/Thms.lean
[peak]: ../../../../../Silmaril/SSA/LawsAudit/Peak/Thms.lean
[havoc]: ../release.md#l1-and-the-two-havoc-rules
[branch]: ../../../../../Silmaril/SSA/LawsAudit/Branch/Thms.lean
[det]: ../../ssa-deterministic-rule.md
