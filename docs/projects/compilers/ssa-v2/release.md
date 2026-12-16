# What the SSA release covers

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*. The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
The [current decisions](current.md) date the Silmaril comparisons.
The [rule comparisons below](#what-the-rules-claim) supplement them
through [e3b45b3ae7](https://github.com/hiloopai/silmaril-lean/commit/e3b45b3ae73218faef77c3d477aaabeff5241367)
on 16 December 2026. This edition also gives a
[standard-heap test for variant simulation](#base-19-simulation-with-a-decreasing-variant).
[Historical checks](checks.md) identify the exact revisions used for
the larger replays.

**The pinned Lean port is complete. The mathematical claims have a
mixed verdict.** All 495 topics have public headers. Some statements
in the notes are false as written. Others require extra typing,
ownership or progress premises. The [checklist](#release-checklist)
identifies the places where a blanket claim would still be premature.

## Public interfaces

These are the release criteria for a library client. The
[independent import test](current.md#check-the-public-imports) resolves
the names in [current-api.tsv](current-api.tsv) and compiles worked
examples. The first column there selects a family or comparison.
For a model, distinguish an interface that **takes** law proofs from
a construction that **supplies** them.

| Goal | What a client can use | Limit of the claim |
| --- | --- | --- |
| Port the original proofs, with their provenance | [Header inventory and replay](checks.md#silmaril-results), including the four topics absent from the source root. [Corrections](corrections.md) preserve differences from the pin. | Later judgments have their own imports. The coverage of the Lean tree says nothing by itself about prose. |
| Generate well-typed terms | [Named forms](../ssa-label-syntax.md) for λ_iter, λ_lab and EEC†, [lexical, block and graph syntax](../ssa-region-syntax.md), [recursive generator](clients.md#generate-a-typed-program) and [concurrent programs](../ssa-csl-audit.md). | `Tm`, `LTm`, `Val`, `Cmp` and `Rgn` track the context and shape. `WfProg` includes a dominance witness. `Ref.RTm` and `CTm` still need a `Der` or `CDer` for a refinement, effect and mode. The graph elaborator may use choice. There is no promised decision procedure for arbitrary entailments. |
| Interpret sequential programs | [Syntactic, indexed and ordinary Freyd, strong Elgot, direct and dual EEC†, relational and powerset models](sequential.md#models), [graded](../ssa-graded-iteration.md) and [higher-order](../ssa-higher-eec.md) extensions. | In EEC† the direct and label effects may differ. On Set a strong Elgot monad supplies a common model. For general bases use the [realization criterion](sequential.md#models). The full interpretation needs the uniformity side conditions. |
| Interpret state, assertions and threads | [Total and partial local heaps, global state, heap algebras](../ssa-heap-local.md), [predicate transformers, dominance and powerset](comparisons/transformers.md), [trees, segments and resumptions](../ssa-resumption-model.md), [pools](../../ssa-pool-bisim.md), [standard heap and RA](comparisons/ra.md). | The local strength uses separating tensor. A partial heap bottom collapses several failures. The scheduler can distinguish faults, blocking, exits and divergence. Some constructions are semantic and noncomputable. |
| Compare signatures, theories and models | [Institution atlas](../ssa-institution-atlas.md), [generic equation diagrams](../ssa-equations.md), [Kleisli image](../ssa-kleisli-image.md), [concrete contract adapters](../ssa-institution-adapters.md). | Satisfaction transports a sentence to a target model and tests the source in its reduct. Reflection of consequence needs enough expansions or a direct argument. Even [zero-premise Set validity differs](../ssa-unconditional-consequence.md). |
| Prove CSL using either interface | [One join theorem in both APIs](clients.md#prove-a-join-contract), [direct and institutional contracts](../ssa-csl-audit.md), [generic shared-state CSL](../ssa-separation-institution.md). | `valid_iff` identifies validity of judgments. Use `sem_iff` for the relational reading of equations. Native total safety tracks levels and obligations. Process completion uses a separate must-terminate predicate. |
| Compare the Let family and λSSA | [LetSeq, LetCase, LetIter and the three parallel forms](integration.md#let-family), [historical equations](../ssa-native-equations.md), [dataflow normal forms](../../../../Silmaril/Calculi/SSABridge/Dataflow/README.md). [Positional LetIter](acceptance.md) reflects λ_iter and inherited λ_lab equations in the abort extension, also on open inputs. | Choose an equation theory, an execution test or a compiler image. The historical theories distinguish some categorically equal terms. Reflection for parallel dataflow uses pure fork operands. |
| Use finite arities, blocks, feedback and MLIR | [Ordered products and sums](../ssa-indexed-krishnaswami.md), [parallel lowering](../ssa-indexed-parallel-lower.md), [nested λSSA](../indexed-lambda-ssa-nested.md), [flat padding](../indexed-lambda-ssa-flat-faults.md), [ordered loops](../mlir-ssa-ordered-traces.md) and [recursive captures](../mlir-ssa-recursive-captures.md). | Use a candidate equivalence to test an independently supplied target. Canonical spelling, the legal padding domain, effects before divergence and the permitted capture grammar matter. |
| Model memory, synchronization, allocation and bulk calls | [Sail selector](clients.md#choose-a-sail-model), [guarded calloc and futex client](clients.md#initialize-a-futex-word), [transferable byte permissions](../../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md). | SC, drained TSO and RA, both race policies, generic and recursive mutexes, atomic words, futex wait/wake/resume, allocator lifetimes and copy/move/fill have public APIs. [Mixed protocols](../../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/README.md) require their own invariants. |
| Give the SQLite library a typed instruction dialect and relate representations | [Dialect and checks by level](#sqlite-dialect). | Symbolic instruction coverage, translation of a typed function and verification of a deployed binary are distinct claims. |

**Availability.** No missing public import was found for these families.
This is a representative test of intended usage. It neither checks
every constructor in every extension nor turns a specification
parameter into a verified concrete implementation.

**End-to-end tests.** [Two runnable clients](acceptance.md) show how
to use a native equation to validate recursive MLIR observations or
transport a total threaded heap contract. The
[Sail lifetime client](../../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md#public-client)
uses the original scheduler across allocation, fork, join and free.

### SQLite dialect

- [Call signatures](../../databases/sqlite-ssa-calls.md) check permitted
  sites, argument/result profiles and lowering to the register ABI.
  [Pointee views](../../databases/sqlite-ssa-call-views.md) use
  `CallsABI.Nominal.Views.Syntax` for `Dialect.voidTerm`. The
  projection can lose distinctions. A signature alone supplies no
  behavior for a foreign call.
- [Simple profiles](../../databases/sqlite-ssa-simple-profiles.md),
  [C](../../databases/sqlite-c-lifting.md),
  [LLVM](../../databases/sqlite-llvm-lifting.md) and
  [MLIR](../../databases/sqlite-mlir.md) compare the indicated bodies
  in typed and erased views. Both LLVM views and the MLIR permission
  tests cover all 19 fixtures. The shared scalar compiler covers 18.
  Keep defined execution, object lifetime and aliasing premises.
- [MachineIR](../../../../tools/sqlite-machine-ir/README.md) translates
  exact instruction bytes. `Dispatch.step_eq` and `program_iff`
  preserve the instruction result including refusal or fault.
  `SSA.program_typed` and `Iter.program_readback` address the
  machine program representations. On the [GCC SQLite 3.54.1 image](integration.md#what-the-counts-measure)
  the inventory has **215,082 sites** and **1,617 distinct nonempty
  function extents**. All sites have a symbolic summary. Reproduce
  with the receipt and `python3 tools/sqlite-machine-ir/inventory.py`
  followed by an output directory.
- [Four entry comparisons](../../../../Silmaril/Machine/MachineIR/Typed/Thms.lean)
  cover three returns and a transfer to a foreign lock call, with
  explicit code, memory and ABI premises. Whole-library linking,
  callbacks and verification of all paths through a deployed binary
  lie outside the instruction-dialect criterion.

## Claims in the 28 notes

Read each row together with the [current amendments](current.md) and
the [sequential supplement](sequential-acceptance.md). The latter
qualifies the term-model remark in `proofs.md` §9.5 by signature.
Names in the first column are keys in [sections.tsv](sections.tsv),
which gives the inclusive source lines. The table groups *statements*
with their arguments. For example, there is one base weakening claim
even though it occurs in the calculus, theorem list and proof. S7 in
the powerset, base and threaded systems denotes three different
comparisons.

An assertion that a counterexample exists counts as a claim, even
inside a remark. An alternative proof of the same proposition is
optional. A proposed new definition or a question with no specified
model or observation cannot be counted as a theorem. A sound new
rule does not establish admissibility in an older table.

| Note keys | Statements and decisions |
| --- | --- |
| `lambda-iter-and-eec`, `proofs` | [§§1–9](sequential.md) cover syntax, derived equations, [the two Freyd presentations](../ssa-freyd-action.md), substitution, translations, duality, semantics and completeness of the two fragments. [Corrections and hypotheses](comparisons/foundations.md) include the parameter of iteration, existence of algebra colimits, pure uniformity, the answer object and consistency. [The translations](comparisons/translations.md) invert up to equations. [Syntactic purity of a computation is not reflected by duality](current.md#eec-duality-and-purity). |
| `ssa` | [Lexical §§1–2](comparisons/lexical.md) and [ordinary §§3–4](comparisons/ordinary.md) include substitution, where laws, dominance, nesting and dead code. Restrict the affected where laws by reachability or syntactic avoidance. DC1 already has a proof. [Paper expression](../ssa-expression-reflection.md) and [region](../ssa-lexical-reflection.md) reflection settle §5.3. [Typed CPS](../ssa-closure-paths.md) covers infinite paths on the emitted graph. |
| `heap-monad` | [§§1–5](comparisons/resources.md) cover the closed tensor, restriction, local monad, commutativity and global realization. [The §4.3 discard remark](current.md#discard-in-the-local-heap-monad) holds for the total local monad. [§6](assertions.md#heaps) includes partial iteration, algebra closure and accessibility. General total iteration and the proposed pointwise PER tensor fail. |
| `lab-assertions-ideas`, `lab-sigma` | [Transformers](comparisons/transformers.md) compare guards, frame failure, promotion, targets A–D and the two readings with observable truth values. Promotion has a nonescape premise. Finite exits, tagged faults and liberal predicates make different distinctions. |
| `lab-assertions-powerset` | [§§1–7](assertions.md#transformers) cover typing, equations, ghost arguments, iteration, soundness and the completeness proposals. [C1 reflection fails](../ssa-powerset-c1.md) even for a finite guarded proof. C2 has a bit counterexample, C3 a common-contract counterexample. C4 uses extensionality and requires derivable typings or complete typing rules. |
| `lab-assertions`, `lab-assertions-theory`, `lab-assertions-proof` | [S1–S13, T1–T3](assertions.md#refinement), [M0–M12, including M5↓ and M6′](comparisons/actions.md), [ghost operations](comparisons/resources.md), [H1–H4](comparisons/implementations.md), [C0–C4](assertions.md#morphisms). Keep the corrected simulation premise and the distinction between exact implementation of an axiom and equality after a reset. See the outstanding rule cases below. |
| `lab-assertions-issues`, `lab-assertions-lean` | [Adopted rules and decisions](comparisons/rules.md) include stoup substitution, composite equations, feedback and admissible names for inhale. [Base S8](../ssa-sequential-exits.md) lifts from one standard typing. Arbitrary specifications, reflection and unconditional ghost erasure have counterexamples. Questions about changing the rules are separate. |
| `lab-assertions-par` | [§§1–2, 6–8, 10](comparisons/parallel.md) cover two-thread scheduling, moving frames, locks, open exits and safety. Even two-way A3 needs name conditions. [§9](comparisons/ra.md) covers history stores, six failed heap equations and initialization, scheduler and lock transfers. [Maximality](comparisons/ra-order.md) holds for separating tests. Overlap can invalidate replacement. The [all-known-sets transfer](../../../../Silmaril/SSA/RALockTranslation/README.md#allocation-before-acquisition) fails without further hypotheses. |
| `lab-assertions-fork`, `lab-assertions-threads` | [Fork plan and thread calculus](concurrent.md) cover dynamic IDs, obligations, wait levels, preservation, progress and totality. [Earlier thread laws](comparisons/contexts.md) use different tables. Stages 7–9 have [RA and private CAS](../../ssa-ra-model-bridge.md) and [fair scheduling](../../ssa-fair-pools.md) results. Fairness of turns, propagation and eventual legal transfer require separate hypotheses. |
| `lab-assertions-monad` | [Segments](concurrent.md#segments), [pools](concurrent.md#pools), [traces](../../ssa-pool-traces.md) and [safe quotient iteration](../../../../Silmaril/SSA/QuotientIteration/README.md). Unbounded thread depth is covered for the typed bridge. Raw first-segment equivalence can lose divergence. General many-to-one pool uniformity fails. |
| `concurrent/README`, `concurrent/theorems`, `concurrent/lean` | [Theorem families and status corrections](../ssa-csl-audit.md#coverage-at-the-reference-revision). In particular a partial nonblocking effect can coexist with a blocked run (§7 of the Lean guide). [T5](concurrent.md#adequacy) asserts nonempty outcomes. Use native total safety for the stronger exclusion. |
| `concurrent/syntax`, `concurrent/proofs-syntax` | [S1–S14](concurrent.md#judgements) and the [constructor inventory](comparisons/rules.md#check-the-public-api). Typing inversion has rule exclusions. Equation and typing transport have different premises. [Total standard S8](../ssa-heap-total.md) holds at both flags. |
| `concurrent/model`, `concurrent/proofs-machine` | [Names, operational endings and moving frames](assertions.md#executions), [A1–A6](comparisons/parallel.md), [exact path for nonblocking](comparisons/nonblocking-paths.md). Equivariance, knowledge of names, locality and the actual model laws matter. |
| `concurrent/proofs-safety` | [K1–K8](concurrent.md#safety), including [K2 literal-name failure](../ssa-pool-names.md), [name-forgetting restrictions](../../../../Silmaril/SSA/SafeTransfer/README.md) and total progress. |
| `concurrent/proofs-monad`, `concurrent/proofs-pools` | [G1–G6 and P0–P9](comparisons/traces.md) with [unbounded P7](../../ssa-pool-bisim.md). Precision is needed for pinned typed reflexivity. The original P6 converse and uniform P4 representation fail. [Typed contexts](concurrent.md#adequacy) still preserve scheduler outcomes. |
| `concurrent/equations`, `concurrent/proofs-laws` | [L1–L4](concurrent.md#laws) and [T1, T1′, T2–T5](concurrent.md#adequacy). Use the [mixed reading of inner and outer equations](../ssa-outer-soundness.md) for full soundness. Outer pool equality alone cannot transfer effects. [Failed equations and repairs](concurrent.md#failed-and-deferred-equations) include lost divergence under simulation. |

### Checks away from the theorem lists

- The [base and threaded constructor inventory](comparisons/rules.md#check-the-public-api)
  counts 123 and 116 constructors respectively. Compare side conditions
  even for the derived rules. A rule requiring two endpoint typings
  does not entail a theorem producing the second typing from the first.
- **Incompatible effect laws.** In concurrent syntax §1.5, F9 would
  compare every pair of effects on impossible inputs. With unconditional
  F5, the comparison of inhale to the unit would make inhale read-only.
  [`inhale_not_le_one`](../../../../Silmaril/SSA/ConcurrentSyntax/Thms.lean#L123-L125)
  excludes this combination. The pinned Lean algebra omits F9.
  [Guarding predicate monotonicity by satisfiability](../ssa-concurrent-syntax.md#corrections-after-the-pin)
  allowed an interim algebra to admit it. Decision 42 drops F9.
- [The purity remark](current.md#eec-duality-and-purity),
  [the finite-path clause](comparisons/nonblocking-paths.md) and
  [the unused lock](../ssa-pool-names.md) are three claims that can
  be missed by looking only at theorem names.
- [The original corrections](corrections.md#at-the-pin) affect
  composition of runs, witnesses, simulation and syntax. Check the
  repaired statement **and** the negative example where available.
  [Coupled effects and the answer object](sequential.md#models),
  [erasable ghosts](../ssa-concurrent-syntax.md), [active read-only
  invariants](comparisons/base-invariant.md) and [private resets](comparisons/implementations.md)
  give examples in which a seemingly stronger conclusion fails.
- [C1–C4 for the tree calculus](assertions.md#morphisms) have other
  answers than the historical powerset tests. Typicality fails even
  with fixed pure data and all typed heap laws when points-to varies.
  Unconditional C2 fails, while all real loop-free standard heap
  programs with two partial typings at a common contract satisfy
  typed C2. C3 depends on the grades. C4 holds at typed endpoints
  with the oracle and extensionality. General C4 fails.

## What the rules claim

### L1 and the two havoc rules

**Proved for the standard heap.** In `concurrent/equations.md`
§4.8 (759–790), exchange and absorption are rules. L1 in
`concurrent/theorems.md` (531–538) asserts their **validity**.
They must hold at every part satisfying the input. The [source
comparison](comparisons/havoc-allocation.md#what-the-pin-asserts)
relates these rules to model condition I5. The note does not claim
that deleting the rules preserves derivability.

Write `H` for exhaling and then inhaling a precise predicate `Q`.
The input entails separate parts for `Q` and the action's declared
precondition at a ghost argument, with arbitrary remainder. After
action `A`, weaken `Q` under the response binder. The same suffix
`r` may use the response. Section 4.1 requires partial typings for
both whole regions. The [semantic proofs](../../../../Silmaril/SSA/ContextsComparison/Motion/Thms.lean)
use their validities. They need no separate suffix typing or size bound.

| Standard primitive | Exchange `H A r = A H r` | Absorption `H A H r = A H r` |
| --- | --- | --- |
| Read, write (including a change of value), allocation, choice | Valid | Valid |
| Free | Excluded. Dropping the guard is false in general. | Valid |

Both typed tree equality (`TEqAt`) and open-pool equality
(`PoolEqAt`) hold in each positive entry. In the
[counterexample](../../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean),
both orders have the same outcomes in every fixed frame. Free first
lets an observer claim **both** cells during the reset. Havoc first
always retains at least one. Even refinement from free first to
havoc first fails. The reset restores the very same value.

The [other literal laws](comparisons/contexts.md#laws) keep their own
premises. In particular, `Std.ax.havocFree` removes a reset of the
**same** cell about to be freed. `freeExhale`, `writeFree` and
`allocFree` also hold. None exchanges free with a separate reset.
The [heap laws](../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean)
require the known cell for read and write-same and separate
preconditions for primitive exchange. The
[ghost laws](../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
retain their functionality, determinacy and availability tests.
In particular, cancellation of inhale then exhale does not license
[exhale then inhale, write-refill or havoc-write](comparisons/parallel.md#equations-in-76-and-a5).
For §4.9, [use of an equation up to havoc](comparisons/contexts.md#laws)
requires a continuation that absorbs the reset.

### Independence over the smaller Lean table

The pinned concurrent signature `Std.ax` omits both general §4.8
havoc rules. [`ActionRules.Laws`](../../../../Silmaril/SSA/ContextsComparison/ActionRules/Defs.lean)
includes them explicitly. Its [soundness theorem](../../../../Silmaril/SSA/ContextsComparison/ActionRules/Thms.lean)
allows either flag. The following results concern **eliminating**
those rules from derivations. They leave L1 valid.

- [Inner flag, #12672](../ssa-havoc-independence.md#exact-comparison).
  One named cell defeats exchange with choice or a changing write.
  Two named cells defeat absorption with either action or free.
  The witnesses have inhabited inputs and both typings. The
  [positive cases](comparisons/havoc-derivations.md) include read,
  unchanged write, empty resets and single-cell absorption.
- [Outer flag, #12678](../ssa-havoc-outer.md). Even all eleven
  exchanges and whole-lock cancellation leave those separations
  intact. A proof needs at least one of fork–join, fork–first and
  newlock–destroy. Sufficiency is open.
- [Allocation, #12673](comparisons/havoc-allocation.md).
  With a suffix typed at the split postcondition, both placements
  have derivations for at most one incoming cell at either flag
  and for any uniform finite bound at the outer flag. Refills
  have no size bound. The general test keeps the fresh address
  private. Opening the binder fails unless `Q` entails emp.
  A single unrestricted derivation in the smaller table is open.

### Check L1 through a public import

[`ValidPlacement`](../../../../Silmaril/SSA/HavocValidity/Defs.lean)
compares each placement with `.after`. These
[corollaries](../../../../Silmaril/SSA/HavocValidity/Thms.lean)
give the exact guard over ℕ, and both positive rules over any
infinite type of names with decidable equality. `inner_iff` checks
any inner law with its side conditions, including the pinned heap
and ghost laws. Save the example as `Client.lean`.

```lean
module
import Silmaril.SSA.HavocValidity.Thms

open SSA SSA.Ref SSA.Std SSA.HavocValidity
open scoped SSA.ProdAlg

example (f : SEOp) :
    ValidPlacement ℕ f .before ↔ f = .read ∨ f = .write ∨ f = .alloc ∨ f = .ch := by
  rw [exchange_iff]
  cases f <;> simp

example (f : SEOp) : ValidPlacement ℕ f .both := absorption f

-- Resetting the very cell to be freed is a different rule.
example {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr ℕ).parts Γ k}
    (x : Tm sig .pure Γ (.base .loc)) (r : CTm (thr ℕ) Γ k .reg) (P : CAssn (thr ℕ) Γ)
    (hs : CValidReg L (CTm.havoc (ptAny x) (.op .free x r.wk)) P)
    (ht : CValidReg L (.op .free x r.wk) P) :
    PoolEqAt (CTm.havoc (ptAny x) (.op .free x r.wk)) (.op .free x r.wk) P :=
  ((inner_iff (.ax (.pinned (.havocFree x r)))).2 ⟨hs, ht⟩).2

#print axioms SSA.HavocValidity.exchange_iff
#print axioms SSA.HavocValidity.absorption
#print axioms SSA.HavocValidity.inner_iff
```

```sh
lake build --wfail +Silmaril.SSA.HavocValidity.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.HavocValidity.Thms
```

### S7 and eliminating a typing premise

Base §4.1 and concurrent §4.1 start with **two** partial typings.
S7 asks which can be recovered from the other. A derivation that
already requires both cannot decide that question.

- **Base.** Theory §1.8 argues for restricted forward β, including
  partial fix unfolding. Calculus §6.1 (2399–2423) and theory §8.3
  also discuss proposed eliminations. The [index by direction](comparisons/base-s7.md)
  distinguishes the asserted independence of the typings for
  `commute` and `replace` from conjectures about other rules.
  With standard effects, [five root value contractions](comparisons/base-root-beta.md)
  preserve mode and grade even with active invariance. Each reverse
  expansion has a counterexample. With the heap schemas in
  `baseSpecs`, all four forward representations preserve mode and
  grade. Unguarded total exhale-to-free fails. In the standard heap
  with an empty region axiom table, [#12677](comparisons/base-endpoints.md)
  recovers partial typings from a derivable equation.
- **Fix β.** [#12684](comparisons/base-fix-beta.md) refutes both
  unrestricted directions with active read-only invariance, even
  under `Std.specs`. A total typing on one side can coexist with
  no partial typing at any grade on the other. The failures persist
  inside either thread of a base parallel head. The [restricted
  forward proof](comparisons/base-contextual-beta.md) still applies.
- **Primitive exchange.** [#12685](comparisons/base-s7.md#independence-of-the-two-commute-typings)
  proves independence in both orientations. Allocation followed by
  choice types totally. Choice followed by allocation admits no
  typing at any exit or grade. Both initial preconditions fit and
  both orders agree semantically. Only the choice contract changes.
  Under the original five contracts this example types both ways.
- **Correction for replacement.** Section 4.10 explicitly types
  the caller at the existential producer postcondition with its
  frame. [#12679](comparisons/replace-endpoints.md) derives the
  implementation typing from that premise and the producer
  typing in any model. This refutes independence in that
  direction. [#12687](comparisons/replace-failure.md) proves the
  specification typing **independent in general**. A weaker valid
  allocation postcondition and one hidden name suffice. At the
  empty-heap exit no grade or mode works, despite agreement in all
  frames. With standard effects, the specification *does* type if
  the caller proof omits replacement or omits read-only invariance.
  The Lean constructor takes the two whole-region typings. Keep
  the separate caller premise when testing the printed claim.
- **Threaded.** `concurrent/theorems.md` S7 (203–220) has its own
  [premise tests](concurrent.md#judgements). Restricted arrow β
  can change the effect while retaining its predicates.
  [Local rewriting and fork–join expansion](../ssa-concurrent-syntax.md#s7-which-side-needs-a-typing-proof)
  have counterexamples. A request to classify every direction at
  every mode and exact grade goes beyond the stated claims.

### Base §1.9 branch, arrow and reset

[#12686](../../../../Silmaril/SSA/BaseRuleRepair/README.md#branch-arrow-and-reset)
accounts for the intermediate terms in proof §1.9 (234–292).
The following results allow all base inference rules. The names
are in `SSA.BaseRuleRepair`.

| Equation | What §4.1 or the rule supplies | What the proof supplies |
| --- | --- | --- |
| Select a branch | Known injection on the precondition, original case and substituted branch typings. | `change_case` types the case with the changed scrutinee at the original mode and grade. With standard effects, `select_left` and `select_right` also recover the substituted branch. |
| Arrow extensionality | Equation between the jumps, both jump typings and both label typings. | `eta` constructs both expansions. With standard effects on the heap and an empty region axiom table, `arrow_iff` needs only the label typings given the equation. |
| Weaken a reset | Precision of `Q`, entailment `Q' ⊢ Q`, the old absorption equation and its two typings, and typing of the new reset. | `ignores_weaken` derives the client's typing at the stronger assertion and uses `absorb_entry` without weakening the client under a binder. The proof uses [effect substitution](../../../../Silmaril/SSA/BaseStructure/Defs.lean), supplied by `heapSubst` for standard effects. The bare `EffAlg` record alone does not supply it. |

### Base §1.9 simulation with a decreasing variant

**Proved with the §4.1 endpoints.** Compare theory §1.9 (318–339),
proof §§1.8–1.9 (212–292) and calculus §§4.6, 4.11. The reference to
numbered premises in §4.11 is ambiguous. [#12681](../../../../Silmaril/SSA/BaseRuleRepair/README.md#simulation-with-a-variant)
takes both the second body typing and the commuting square, as the
proof uses both. The square says that changing entry before a round
of the first body agrees with changing entry after a round of the second.
The first body decreases in an equivariant well-founded relation.
The common exits and the change of entry each have a partial typing.

| Which typings? | Decision in the original base calculus |
| --- | --- |
| Two endpoints of the contracted square and the right endpoint of the conclusion | Required by the two-typing convention. Use `variant` or `variant_ungraded` for arbitrary models and effects. The decreasing-body premise already gives the left endpoint. |
| Change of entry applied to the second projection | `project_lab` derives this with its grade and mode intact. |
| Second loop after unfolding and first body after plugging in the competitor | `variant_let` uses stoup lets. The final equation follows without the old intermediate `unfold'` and `plug` typings. This proof does not assume that unrestricted substitution preserves typing. |

For the standard heap and effects with an empty region axiom table,
[#12677](comparisons/base-endpoints.md) extracts both partial typings
from any derivable label equation. This leaves **one further endpoint
check** after the loop data and the square. Use
[`variant_iff`](../../../../Silmaril/SSA/BaseRuleRepair/Criteria/Thms.lean)
when the grades on the loop data match. Use
[`variant_ungraded_iff`](../../../../Silmaril/SSA/BaseRuleRepair/Ungraded/Thms.lean)
when they were chosen independently. In the latter test the right side
must type at the stated assertions with effect promises erased on both
stoup and exits. This is necessary and sufficient. It does not decide
whether the loop data themselves imply that typing.

Here `Proven` selects `Std.specs ℕ` and the standard effects.
The exits were typed against `K'`, while the loop bodies expect `K`.
Only their assertions must match. `same` checks this after erasing
the grades. Use `.mpr` to build the equation from the right typing
or `.mp` to extract the erased typing. Save this example as `Variant.lean`.

```lean
module
import Silmaril.SSA.BaseRuleRepair.Ungraded.Thms

open SSA SSA.Ref SSA.Std SSA.Nom SSA.BaseRuleRepair
open SSA.BasePreservation.Escape (Proven)

variable {Γ : Ctx sig} {l k j j' : sig.LTy} {O : sig.Ty}
  {L : LTyR (model ℕ) Γ l} {K : LTyR (model ℕ) Γ k} {J' : LTyR (model ℕ) Γ j'}
  {N : LTyR (model ℕ) (O :: Γ) j}
  {s : RTm (model ℕ) Γ l (.lab k)} {t : RTm (model ℕ) Γ (.prod k j) (.lab j)}
  {t' : RTm (model ℕ) Γ (.prod k j') (.lab j')} {h : RTm (model ℕ) Γ j' (.lab j)}

example (ρ : (model ℕ).ty O → (model ℕ).ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n)) (wf : WellFounded ρ)
    (smaller : Proven (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    {K' : LTyR (model ℕ) Γ k} (same : K'.set .none = K.set .none)
    (exits : Proven (.lab .part L s K'))
    (body : Proven (.lab .part (.prod K J') t' J'))
    (entry : Proven (.lab .part J' h N.ex))
    (square : Proven (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex))
    (right : Proven (.lab .part L (h.ssubst (.fix s t')) N.ex)) :
    Proven (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  (variant_ungraded_iff (Sg := specs ℕ) (fun _ _ _ _ bad => bad) ρ hρ wf
    (erase smaller) (same ▸ erase exits) (erase body) (erase entry) square).mpr (erase right)

#print axioms SSA.BaseRuleRepair.variant_ungraded_iff
```

```sh
m=Silmaril.SSA.BaseRuleRepair.Ungraded.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true -DautoImplicit=false Variant.lean
lake env leanchecker --fresh $m
```

### Lock claims in the two schedulers

| Pinned passage | Decision |
| --- | --- |
| Parallel §§8.1, 8.7–8 | The finite context excludes creation, passing and hiding. The [§8.8 pool proposition](../../../../Silmaril/SSA/RetainedNames/README.md) uses supported trees and posts, designated transfers and local triples for **every** initial set of known names. The [whole-thread comparison](../../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) has extra hypotheses for reflection. Allocation before acquisition can defeat the local converse without refuting the pool proposition. |
| Parallel §9.4(c,d) | [Proved](comparisons/ra.md#three-lock-interfaces) for action triples, a critical section with a fixed-domain guard and stepwise parallel safety under the registry and support hypotheses. An unrestricted nominal registry is a proposal. [#12666](../../../../Silmaril/SSA/RALockRegistry/README.md#one-family-for-each-view-name) refutes the all-keys construction with discrete free flags and the original shared post. A free entry's footprint must be public. |
| Threads §§3–4.2 | [#12671](../../../../Silmaril/SSA/RALockRegistry/README.md#dynamic-locks-in-the-standard-pool) covers actual creation and destruction in the dynamic standard RA table. Require `SafeD`, well-formed memory, a current root view on the owned part and a reservation covering the root and live heap support. `closed_exit` preserves binders, reply, live heap and the main outbox part for posts monotone in known names. `supported_correct` gives the framed, knowledge-independent contract for a finitely supported consequence. |

These are partial-correctness and safety results. They permit blocking
and divergence and do not identify the two schedulers.

## Release checklist

The first three checks concern the library itself. The next table
limits a stronger claim that every mathematical assertion is
formalized at its original hypotheses. A refutation closes the
unrestricted statement. It need not decide all its special cases.

- [x] **Source coverage.** Keep the notice, hashes, source paths,
  heading ranges and pinned public names stable. Keep changes at
  [418a92e](../../ssa-krishnaswami-dec16.md) and
  [b387723](corrections.md#history-frames-and-erased-results-at-b387723)
  on 16 December 2026 separate. Their history model distinguishes
  [public and raw observations](../../../../Silmaril/SSA/RAVPool/README.md).
  [Private initialization](comparisons/ra-programs.md) compares
  closed non-atomic programs after hiding the marker and initial write.
- [x] **Importability.** [Build the public examples](current.md#check-the-public-imports)
  with warnings fatal, check the transitive axioms and replay new
  statements. Use the [dated instructions](checks.md) to reproduce
  the pinned kernel results.
- [x] **Usable comparisons.** The [model and language index](#public-interfaces)
  identifies the input certificates, judgment and observations.
  It covers direct and institutional CSL and distinguishes one-way
  preservation from reflection for the specified translations.

### Outstanding statement checks

| Item | Scope of the outstanding comparison |
| --- | --- |
| **Base S4, theory §1.6 (270–289), proof §1.6 (146–190)** | If the restriction on read-only invariance applies only to the receiving stoup, do typing and equation substitution hold for an unrestricted inserted label? The [two substitution proofs](../ssa-base-structure.md#exact-effects-with-replacement-16-and-18-s4-and-s7) leave the case where its typing needs both replacement and read-only invariance. The known counterexample uses active invariance on the receiver. |
| **Base record equations, theory §1.9 (318–339)** | [`record_meet` and `record_ex`](../../../../Silmaril/SSA/RuleCorrespondence/Records.lean) require effect substitution and replacement-free proofs across the argument binder. Do the equations follow when the original premises may use replacement? The meet and existential **typing** rules already exist. |
| **Completeness of the textual audit** | Verify any claim of exhaustive coverage by matching each assertion, including unnumbered directions, hypotheses and counterexamples, to a public theorem or explicit exception. The 1,009 indexed intervals cover 29,356 lines. A partition and a set of typechecked names cannot certify equivalence of every sentence to its Lean statement. |

### Ownership tests in the standard heap

**Proved in [#12680](comparisons/heap-ownership.md).** Three comments
in the pinned Lean development assert specific failures of A5 without
ownership. Import `Silmaril.SSA.HeapOwnership.Thms` for
`SSA.HeapOwnership.write_not_refNom`, `exhales_not_refNom` and
`havoc_not_refNom`. Each refutes `RefNom` in the indicated direction
and hence `AgreeNom`. These are process observations. The
[positive laws](comparisons/parallel.md) retain their ownership premises.

| Source claim | Minimal test and observation |
| --- | --- |
| [Eliminate an unowned write](../../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Defs.lean#L36-L41) | Start at the empty part with a stationary frame holding a cell at 1. Writing 1 can exit with the frame intact. Writing 0 then 1 cannot match the exit. `Std.write_stay` constrains the first step. |
| [Exchange two exhales](../../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongComm/Defs.lean#L33-L40) | Use exact cells at distinct keys and own only the first. After releasing it the environment can take that cell as its frame. Exhaling the absent cell first cannot cover the second observer state. Keep both families determinate. |
| [Remove havoc before exhale](../../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongHavoc/Thms.lean#L22-L26) | Start with a cell at 0. The weaker family accepts any contents and the stronger requires 1. Exhale of the weaker family permits the same frame change. Havoc of the stronger followed by exhale of the weaker cannot match it. Retain determinacy and entailment. |

The [three release failures](../../../../Silmaril/SSA/SeparationComparison/Release/Thms.lean)
use a similar observer for different equations. The [RA overwrite test](comparisons/ra-overwrite.md)
observes histories. The [base exhale test](../../../../Silmaril/SSA/GhostWitnesses/Order/Thms.lean)
observes escaping names. Neither test decides these moving-frame claims.

### Questions distinct from these obligations

- **Base S2, exact standard contracts.** [General weakening fails](../ssa-base-structure.md#counterexample-to-general-weakening-13)
  for a weaker valid allocation contract. Under `Std.specs` the
  [one-sort test](comparisons/base-endpoints.md#how-small-can-a-failure-of-s2-be)
  remains open. [Generation](comparisons/base-inhale-new.md) and
  [coarse observation](comparisons/base-coarse-observe.md) recover
  equations even when replacement cannot be the last inference.
- **Conjectures with a specified test.** General threaded S8,
  uniform M9 derivability and I9-only M8 derivability have negative
  answers. The [standard partial outer S8](../ssa-heap-exchanges.md)
  and [fixed-table M9](comparisons/standard-reset.md)
  are narrower questions. [Restricted M8 validity](../ssa-finite-exchange.md)
  uses an ownership and exchange certificate. Other variations
  include [standard pool feedback with infinite ghost choice](../../ssa-local-divergence.md),
  [standard-only context representation](comparisons/contexts.md)
  and [pool-only determinism](../ssa-deterministic-rule.md).
  These cannot reopen an unrestricted statement already refuted.
- **Language coverage.** A single theorem preserving and reflecting
  every historical native equation, execution and memory effect would
  fail on existing counterexamples. A wider translation needs a
  specified repaired relation for each native grammar and fork, a
  lowering for the admitted MLIR dialects and an observation of
  interference. Extending the Sail adapter to arbitrary resource
  lifetimes, waits and schedules requires fresh progress and
  permission proofs. Agreement up to the first conflict leaves
  contextual refinement with reachable UB separate.
- **Smaller signatures and new schedulers.** The [havoc independence
  tests](#independence-over-the-smaller-lean-table) and proposals
  to change the [parallel lock registry](#lock-claims-in-the-two-schedulers)
  have separate decisions above.
- **Future designs.** Divergence-sensitive equality with escaping
  children, an order exposing deadlock, a greatest order for
  overlapping peers, full DKL adequacy, linear value contexts,
  changing the scheduler or data sorts and a new finitary assertion
  oracle would change the model, language or test. They are outside
  the coverage claim for the pinned library.
