# Message passing, pool refinement and private names at a2ebf544

[Neel Krishnaswami][credit] asks which triples survive refinement in
*ssa-v2* at `a2ebf544f396e3308a97fe978015623e04822480`.
**[Fixed return posts transfer](outbox.md) on the released pool order.
Posts that count private names can distinguish equivalent programs.**
Observing a jointly stuck pool still leaves those names hidden.

This revision also [proves a release/acquire message program](../krishnaswami-message.md). The
proposals for sequentially consistent pools below have a different
status. The names G1–G4 and H1–H4 here refer to `refinement.md` §4.9
and `invariant-safety.md` §4 under `notes/concurrent/`. They are
independent of the labels in the [original release checklist](../release.md).

## What the new CAS program proves

The child writes 37 at a private cell `x`, then publishes it by exchanging
the shared flag `y` for 1. The parent retries `cas(y, 1, 2)`, reads
`x` **before joining** the child, then unshares and frees `y`.
The flag holds ownership of `x ↦ 37` at 1 and the empty resource
at every other value. Success transfers that ownership to the parent.
A mismatch may read a stale 0 even after publication. The program
discards the reply and keeps its token.

For the atomic history machine, `MsgSem.msgPass_triple` uses the
equivariant formula family and fork annotations with a view-monotone
interpretation. It derives the required precisions and gives the
result 37 with ownership of some cell containing 37. At the concrete
instance, `msgPass_not_faults` excludes faults at every initial memory
and view, and `msgPass_exits` gives 37 on every exit. Neither theorem
bounds the retries or promises an exit. Compare the [lock and
counter](cas-use-23870e57.md) and the [CAS step rule](cas-outcomes.md).
The [layer guide](../krishnaswami-message.md#choose-a-layer-import)
maps the relocated names to public imports and explains where these
imports expose more than the corresponding source layer.

## Three choices in the pool semantics

1. **What is compared?** The released `LeSRev` compares ends, observer
   states reached, divergence at an observer state and infinitely many
   marked moves. The [fifth observation](observations.md) records that
   at some reachable observer state a thread remains, none is at bottom,
   and neither the pool nor its environment can move.
2. **Which programs may be compared?** Both sides of the released
   order satisfy annotated safety (`SafeDRev`, S) for any return.
   Part 4.11 proposes replacing this premise by absence of local
   faults on all runs. It also requires validity of the replacement
   pool. Adding a fifth observation alone retains the old domain.
3. **What can a post inspect?** S checks every part allowed by a join
   or lock formula. The proposed run validity (R) checks actual parts.
   Its return clause tests the principal thread's outbox at *every*
   reachable state, excludes other results, and indexes the post by
   all names known there. An observable result need not reveal that index.

### H1–H4 on the released domain

In the calculus, [`PostL`][post] assigns a fixed set of parts to each
exit. The name-count tests address the wider quantification over
`Post K` in `invariant-safety.md` §1.1.

| [Run validity API](outbox.md) | Scope |
| --- | --- |
| H1 · `Outbox.Valid` | Sufficient conditions for R. Besides support and the outbox clause, require fault freedom, a local frame condition on fresh outcomes, and the principal's stop post already at a live stop node for all later reservations. |
| H2 · `valid_of_safe` | Both posts grow with the known set. For the outbox alone, `returns_of_safe` needs only the return post to grow. |
| H3 · `valid_constant`, `valid_down` | In both cases the stop post grows. A fixed return post needs no further law. For an indexed return post, use W1 and `Independent`. The lower side's S supplies the stop and fault guarantees. |
| H4 · `N5.separation` | With both annotations `l ↦ −`, the actual exit keeps `l ↦ 0`. S demands acceptance of all cell values. Narrowing the annotation recovers S with the same erased tree. |

### Testing a knowledge-indexed post

Write `D` for the initial reservation and `K` for the names known
when a result is observed. A start may reserve more than `D`.
By [`independent_iff`][indexed], for a monotone post it suffices to
check that membership at `K` implies membership at `D ∪ supp z`
whenever this set is contained in `K`. Here `z` pairs the result with
its part. For a lower bound `n` on the count, `atLeast_independent_iff`
requires that `D ∪ supp z` already have at least `n` names for every
such pair. This characterizes the independence premise of H3.

| Post | Test and consequence |
| --- | --- |
| Exactly as many names as in `D` | `fixed_count` refutes unrestricted H2. Immediate return satisfies S at `D`. Start with one more name and the outbox clause fails. |
| At least one more name than in `D` | `hidden_count` refutes unrestricted H3 for four observations on standard N5. The child id remains known after the handle is consumed. Immediate return is equivalent and can leave the count unchanged. |
| At least three names, starting with two | `stuck_count` refutes the same transfer with **all five** observations. In the token model, create and destroy a fresh lock, then return. The lock disappears from the table. Immediate return can use just the initial two names. |

The last two tests are monotone and invariant under permutations
(`atLeast_mono`, `count_rename`). In both, one side satisfies
`Outbox.Valid` and the other fails even `Outbox.Returns`.
`incompatible` applies to **any**
proposed validity that includes S for this post and enforces the
outbox clause. Changing the fault or stop clauses alone cannot give
H3. This is why §4.11 asks whether a post is independent of names
outside the initial reservation and the support of the result and part.

## What remains of Part 4

| Claim | Evidence and limit |
| --- | --- |
| G1–G2, §§4.1–2 | In the [replacement proof][replace], simulations reflect absence of transitions. With known states, W1 and equivariance, extending the name set preserves it. Halting the observer exposes a pool at rest. Moving a sibling into the observer preserves transitions but hides its bottom flag. Full deadness must also exclude bottom in the sibling. |
| G3 and §4.5(ii) | [`Order.replace` and `Order.return_rigid`](observations.md) prove replacement in good pools and the reverse comparison below return. The latter settles the finite renaming issue. Bottom and always-ending deterministic comparators are separate claims. |
| G4, §4.3 | At lock shares the proposed observation distinguishes both orders of acquisition and defeats erasing an acquire/release pair. The [closed two-lock test](../../guides/ssa-deadlock-outcomes.md) uses a scheduler. G4 asks for named **open** environments. Whole-lock commutation is a separate sketch. |
| (T), §4.11 | For a live thread in a fitting pool, exclude bottom and check local faults first. A faulty thread may still have a step. For example, a read from an empty owned part can succeed on a sibling's cell. Passing the local test means safety on every frame and preservation of that frame on each fresh outcome. See the [classification of steps and waits][outcomes]. |
| §§4.4, 4.6–7 | For P7/P9(a) and the P5 bridge to scheduler blocking, track I0 explicitly. A nonfaulting action with no outcome counts as scheduler blocking even while a sibling can step. The standard heap has I0. For non-atomic RA step 1 the [reverse deadlock implication][ra] already holds at starts free of reachable RA faults. This does not prove adequacy from R alone. |
| N6–N8, invariant safety §1.3 | N6 puts a fault on a branch no run should take. N7 uses a child at bottom to challenge the converse R ⇒ S even for singleton formulas. N8 asks for 2 on return from two locked increments. Equality to a straight write and a total typing of N5 are explicitly guesses. |
| O1–O4, §§4.2–3, 4.11 | A full calculus on the larger domain still needs simulations and laws for valid pools. In particular, prove composition of units, sequencing, frame, forgetting and loop cuts with enough rounds to preserve the final roots. Recheck the surviving equations and typed contexts before using subsumption. Name-preserving loop uniformity and the [unrestricted rule](../corrections.md#pool-uniformity) are different obligations. |

An environment that records all results can preserve their values and
parts without recovering the final name set. On the larger domain the
stop event and exclusion of child returns also need justification.
A final table alone need not retain a stopped thread's deposit.
The proposal for total typing needs a class of environments respecting
levels and obligations. Joint stuckness does not detect starvation.

## Changes since 23870e57

Of the 45 Markdown notes, 29 are under `concurrent/`. Comparing the
two trees after applying Krishnaswami's path and name changes gives
the following inventory.

| Notes | Change beyond references |
| --- | --- |
| `concurrent/ra/{README,cas}.md` | Message proof, §§7.4–5 and 9. The new Lean leaves are `RA/Atomic/Msg` and `InstMsg`. `Triple`, `Flip` and `Inst` supply or reuse supporting lemmas. |
| `concurrent/{README,lean}.md` | New note and layer map. The move assigns 688 leaves to Generic, Models, SC and RA. The SC names move under `SSA.SC`. |
| `concurrent/refinement.md`, new `concurrent/invariant-safety.md`, `lab-assertions-fork.md` §9 | Decisions 64–66 request preservation of safety, the stuck observation and downward transfer of effects. Section 4.11 reports file-level G proofs. Their Lean declarations and the proposed `ValidRuns` are absent from this revision. |
| `concurrent/safety.md` §4.4 | [Atomic name laws][names] depend on the clause family. Forgetting needs equivariance, W1, a forgetting law and support bounds. Freely choosing a parameter whose names must already be known can invalidate forgetting. See [the change at allocation](protocols-1e57f9a6.md#what-changed-at-allocation). |
| `concurrent/signature-proposal.md` §1.7 | B0 extends the signature. B1–B7 describe a further split between interpretation and machine, resource transfer at operations and separate soundness obligations. These changes, cross-signature TR2 and a full atomic calculus are outside the shipped message proof. |

The other 19 concurrent notes change only references and two are
unchanged. Outside that directory, seven change only references and
eight are unchanged. The [revision table](../delta-message.tsv) gives
paths and hashes for all 35 changed notes. The [other advertised
refs](revisions-dec16.md) still have the same five tips at this cut.
Only `pool-table` has a commit outside the history of `master`. It
adds no G or H proof. The [original record and weakening questions](../release.md#outstanding-statement-checks)
are unaffected.

## Check the comparisons

Save the Lean block as `Client.lean` and run the following from the
repository root.

```sh
lake --wfail build +Silmaril.SSA.Refinement.IndexedPosts.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.Compatibility.Total.Thms \
  +Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.IndexedPosts.Thms
```

```lean
import Silmaril.SSA.Refinement.IndexedPosts.Thms
import Silmaril.SSA.KrishnaswamiDec16.Compatibility.Total.Thms
import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

open SSA SSA.Nom SSA.SepAlg SSA.Machine SSA.Refinement.Observations

-- A fixed assertion plus knowledge of the returned pair passes the H3 test.
open SSA.Refinement in
example (D : Finset ℕ) (P : Set (PUnit.{1} × Outbox.N5.Resources ℕ)) :
    Outbox.Independent D (fun K => {z | z ∈ P ∧ supp z ⊆ K}) := by
  have hm : Monotone (fun K : Finset ℕ => {z | z ∈ P ∧ supp z ⊆ K}) :=
    fun _ _ h _ hz => ⟨hz.1, hz.2.trans h⟩
  apply (IndexedPosts.independent_iff hm).mpr
  exact fun _ _ _ hz => ⟨hz.1, Finset.subset_union_right⟩

-- H3. The five observations agree but the outbox posts differ.
open Examples DetCounter SSA.Refinement SSA.Refinement.IndexedPosts in
example :
    Order (mach ℕ) sem {dead} (fun _ => ∅) {0, 1} (Tree.ret PUnit.unit) temporary owned ∧
    Outbox.Valid (mach ℕ) sem (atLeast 3) (fun _ => ∅) {0, 1} temporary owned ∧
    ¬ Outbox.Valid (mach ℕ) sem (atLeast 3) (fun _ => ∅) {0, 1} (Tree.ret PUnit.unit) owned := by
  obtain ⟨h, _, _, yes, no⟩ := stuck_count
  exact ⟨h, yes, fun hv => no hv.returns⟩

-- G1. Moving the sibling into the environment hides its bottom flag.
example {U : Type} (L : Sys3 U) (F : U → Prop) (s : U) :
    (¬ L.joined.bot s ∧ Disabled L.joined s) ↔
    (¬ (L.apart F).bot s ∧ Disabled (L.apart F) s) ∧ ¬ L.bot₂ s := by
  simp only [Disabled, Sys3.apart_tr_iff]
  change (¬ (L.bot₁ s ∨ L.bot₂ s) ∧ _) ↔ (¬ L.bot₁ s ∧ _) ∧ ¬ L.bot₂ s
  tauto

-- §4.7. Reuse the earlier equivalence at the later deadlock predicate.
example {A W Mem X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
    {M : Machine A S W} (R : RAV.Over M Mem)
    {c : St A S X × RAV.Views A} {m : Mem}
    (h : ¬ RAV.RPoolFaults R.MR c m) :
    RAV.RPoolDeadlocks9BA R.MR c m ↔ M.withSched.Blocked (run c.1) (R.erase m) :=
  RAV.rpoolDeadlocks_iff_blocked R h

#check SSA.Std.step_nonemptyD16
#print axioms SSA.RAV.rpoolDeadlocks_iff_blocked
#print axioms SSA.Refinement.IndexedPosts.stuck_count
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[indexed]: ../../../../Silmaril/SSA/Refinement/IndexedPosts/Thms.lean
[replace]: ../../../../Silmaril/Proofs/SSA/Refinement/Observations/Replace.lean
[ra]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Compatibility/Total/Thms.lean
[names]: ../../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/SafeNames/Thms.lean
[post]: ../../../../Silmaril/SSA/Krishnaswami9BA/Conc/Safety/Defs.lean
[outcomes]: https://github.com/hiloopai/silmaril-lean/blob/d9ebcb3aeff322ddee8d448d649251e8f65c53f7/docs/ssa/ssa-v2/comparisons/localoutcomes.md
