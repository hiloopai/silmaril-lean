# SSA-v2 · current coverage

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
wrote *ssa-v2*. The reference stays at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For the earlier λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
This page tracks new Silmaril comparisons against that fixed text.
It takes precedence over the [dated questions](README.md#outstanding-comparisons)
where the two differ. The [source indices](README.md#find-a-result)
and [kernel replay totals](checks.md) retain their original cutoffs.

The [latest decisions](#rule-premises-and-counterexamples) supersede
the corresponding open questions in the earlier tables.

**Start here**

- [Decisions since the replay](#changes-since-the-historical-matrix)
- [Evidence by note and claim](release.md#claims-in-the-28-notes) and
  [the finite release checklist](release.md#release-checklist)
- [Model and syntax APIs](release.md#public-interfaces),
  [three worked clients](clients.md) and [independent import tests](#check-the-public-imports)
- [Validate a native rewrite](acceptance.md) for recursive MLIR or
  a total threaded heap program

## Changes since the historical matrix

Public main through [`e3b45b3ae7`](https://github.com/hiloopai/silmaril-lean/commit/e3b45b3ae73218faef77c3d477aaabeff5241367),
16 December 2026, plus this guide's test for independently graded loop components.
The starting point is the **evidence cutoff**
`bb9e1c6` in [#12621](https://github.com/hiloopai/silmaril-lean/pull/12621).
Some results below merged before that guide itself. The numbered
[import tests](current-api.tsv) cover 59 merged proof PRs.
The earlier checks of [360 names](https://github.com/hiloopai/silmaril-lean/blob/d8f664f9c0474645416b137479ac83f52fdd1fc3/docs/projects/compilers/ssa-v2/current.md)
and [400 names](https://github.com/hiloopai/silmaril-lean/blob/a74a59c11938f2dadd8fac6ca927e70c3ce40fa1/docs/projects/compilers/ssa-v2/current.md)
are reproducible at their own revisions.

### Rule premises and counterexamples

| Claim | Decision and public clients |
| --- | --- |
| Base §1.9 · #12677, #12681, #12686 | [Branch selection, arrow extensionality and reset weakening](release.md#base-19-branch-arrow-and-reset) account for the intermediate terms. Reset weakening uses effect substitution. [Variant simulation](release.md#base-19-simulation-with-a-decreasing-variant) avoids typing either substituted intermediate. On the standard heap with standard effects and an empty region axiom table, the square provides its own typings. Use `variant_iff` or `variant_ungraded_iff` to check the right endpoint. |
| Base S7 · #12669, #12670, #12676, #12684 | [One-sided typing](release.md#s7-and-eliminating-a-typing-premise) holds for the five root value contractions and four forward heap representations in the stated tables. [Fix β](comparisons/base-fix-beta.md) can lose all typings in either direction with active read-only invariance. |
| Base S7 independence · #12679, #12685, #12687 | **Decided for general contracts.** Both [exchange typings](comparisons/base-s7.md#independence-of-the-two-commute-typings) are independent. For [replacement](comparisons/replace-failure.md), the specification typing is independent. The printed caller premise and producer typing imply the implementation typing. |
| Concurrent L1 · #12672, #12673, #12678, #12683 | [All five primitives](release.md#l1-and-the-two-havoc-rules) satisfy absorption. Exactly free can fail exchange. [Independence](release.md#independence-over-the-smaller-lean-table) tests a smaller signature and does not retract validity. |
| A5 · #12680 | [All three ownership tests](release.md#ownership-tests-in-the-standard-heap) refute nominal process refinement without the relevant owned part. Whole-heap equality can miss this failure. |
| RA locks · #12666, #12671 | [Dynamic standard exits](release.md#lock-claims-in-the-two-schedulers) satisfy supported framed contracts under the safety, initial reservation and current-view hypotheses. The parallel registry with discrete free flags has a different public-name requirement. |
| Heap monad §4.3 · #12688 | [Discard to the separating unit](#discard-in-the-local-heap-monad) is unique for total local computations. Pure discard needs empty footprints. Partiality adds one distinct bottom per footprint. |
| Sequential proofs §9.5 · #12674 | [Kleisli image at the syntactic base](sequential-acceptance.md#which-model-and-which-image) depends on the signature. A pure unit-to-zero signature is inside, a single effectful tick is outside. This says nothing by itself about equality of consequence. |

### Additions to the comparison in #12664

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Native LetIter · #12662](../../../../Silmaril/Calculi/SSABridge/Reflection/README.md) | **Equivalence at the translated signature.** The native abort extension preserves and reflects all intrinsic λ_iter equations for open terms and both endpoint bounds. It also tests λ_lab equality through `D`. | The historical test needs abort sequencing on both sides. The [worked examples](acceptance.md) combine the result with recursive MLIR (#12661) and total heap S8 (#12652). The partial separation (#12659) still applies. |
| [Sail lifetimes · #12663](../../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md) | **Proved for finite admissible words.** CSL supplies exclusive byte permissions even across allocation and free. SC, synchronized RA and drained FIFO TSO agree on replies and the final heap. Both race checks pass. | Numeric single-byte tickets, successful fresh allocations and no reuse within the word. Replay gives a pinned path. It does not characterize all source schedules. |
| [Base S2, S7 at an observation · #12665](comparisons/base-coarse-observe.md) | **Directional.** Under functionality and the required resource, eliminating a head observation preserves the exact typing and yields an equation. Insertion can lose every typing even for a unit reply. | In the forwarding example, replacement as a last rule requires all caller environments to have empty name support. A different derivation preserves the equation. This leaves S2 open. |
| [Parallel §§8.1, 9.4(d) · #12666](../../../../Silmaril/SSA/RALockRegistry/README.md) | **Obstruction to a proposed extension.** A free lock's view key and guarded domain at exit must be public in the restricted outcome. Registering all legal keys can make the parallel post unsupported, excluding every exit. | The free flags carry the discrete action. The key-indexed family itself can respect permutations. The finite lock context of §8.1 excludes creation and hiding. See [the checklist](release.md#questions-distinct-from-these-obligations) for the later dynamic table. |

### Judgments and observations in the notes

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Base S2, S7 · #12626](comparisons/base-total-exits.md) | **Proved on embedded λ_lab.** `producer` recovers a stronger fresh exit even when the private name escapes. Contextual stoup β in either direction preserves mode, contract, grade and the equation, even with total loops and active read-only invariance. | The producer certificate uses a total typing at the one-name exit. Ghost terms have [counterexamples](comparisons/base-invariant.md). |
| [Base S2, live names · #12649](comparisons/base-live-names.md) | **Restricted weakening.** At a one-name replacement site, a private name may survive in the result or the heap. For each inhabited input either preserve visible names under substitution or exhibit one unbound exit. Together with producer certificates this covers nested replacements. | Unrestricted weakening in the fixed standard table is open. A failure would need a non-read-only ghost producer with one bound name live on every run at a newly exposed input. Failure to reapply replacement need not preclude another derivation. |
| [Base S2, S7 at a ghost binder · #12660](comparisons/base-inhale-new.md) | **Directional.** From an empty-heap location inhale derive generation at the same mode, exit and grade. The reverse can lose every typing. Recoding the producer can recover replacement equations even with live names. | Given ordinary transport of caller typings, final replacement is possible exactly when the original producer has a stronger total nonblocking typing. `Test.parallel` recovers a comparison by a different proof. |
| [Base S7 at a parallel head · #12635](comparisons/base-par-beta.md) | **Typing holds for embedded rewrites.** Either thread can change by any λ_lab equation. **Congruence fails.** Four typable spellings of one tree have four distinct equation classes. | Standard contracts, empty base table. On inhabited inputs the head forces partial mode and no effect promises. Ghost stoup β can lose all typings in either direction on either side. |
| [Threaded S8 · #12652](../ssa-heap-total.md) | **Proved with one total typing on the standard heap.** Full λ_lab equality, either flag, region or label. Retains the contract and effects. | [Two partial typings fail for the inner flag](../ssa-heap-cycles.md). Even [all eleven exchanges · #12659](../ssa-heap-exchanges.md) fail. At least one of four cancellation laws is necessary. The full partial outer case is open. [Two total typings can fail with other contracts](../ssa-total-exits.md). |
| [Base M8 · #12638](../ssa-finite-exchange.md) | **Restricted validity.** With separate preserved ownership and primitive exchange at every exposed pair, both prefixes total or both finitely branching in every frame suffice. | Mixing the two restrictions fails. Grades alone can hide a ghost action. [Semantic exchange with I9 and nonblocking](comparisons/actions.md) holds. General derivability under I9 fails. |
| [Base §4.9, M9 · #12632](comparisons/resources.md#m9-and-the-rule-for-loops) | **Negative for uniform derivability.** Even the local removal equation, valid in the token model, is underivable with either the bare table or the extra valid round premise. Registering refill derives removal and the loop conclusion. | [#12623](comparisons/reset-separation.md) needs the added premise for the loop separation. Semantic M9 [holds](comparisons/reset-reflection.md) with precision, the round premise and either endpoint typing. |
| [Base M9 at the fixed standard contracts · #12657](comparisons/standard-reset.md) | **Local removal fails in the empty equation table.** A precise predicate on three addresses gives typed endpoints with equal nominal outcomes and no removal derivation. | No total deterministic map can absorb that reset there. The separating observer accepts loop instances with a derivable premise. Admissibility of the loop rule for `Std.specs` remains open. |
| [Historical powerset C1 · #12641](../ssa-powerset-c1.md) | **Reflection fails.** One call with two ghost arguments gives a finite guarded proof at two independently typable endpoints but no finite §4 proof, even pointwise. The equation holds in every §6 implementation. | Also excludes abstract classes with the framed guard law. Intersection of semantic exit guarantees obstructs unconditional completeness even at reflexivity. §7.4 leaves the class unspecified. Optional extensionality changes the rules. |
| [Concurrent L1, §§4.8, 4.11–12 · #12628, #12634, #12643, #12650, #12655](concurrent.md#havoc-in-the-original-concurrent-table) | **Partial derivability.** The table separates exchange from absorption by action, size and equation flag. Use `response_iff` to reduce all frames and typed suffixes to one unframed return. | A single existential formula cover requires a uniform size bound. The family of bounded allocation proofs gives unrestricted semantic pool equality. It supplies no single unrestricted derivation. Free can fail exchange. |
| [Concurrent model §5.8, L3a · #12648](comparisons/nonblocking-paths.md) | **Proved.** Nonblocking tests completion on the same covered finite path, even with repeated observer states. Recording history is allowed in the universal test. | Completion can change the thread run and may diverge. It does not promise a return or extension of every execution. |
| [Single-action nonblocking · #12656](comparisons/nonblocking-paths.md#one-action-and-the-additive-reset) | **Exact frame condition.** For a primitive followed by return, each fitting frame and finite name avoidance set must admit some frame-preserving step. | A reset on additive resources always has a successor but fails this test. Adding the option to stay put passes the test without making the action persistent. |
| [K2 · #12654](../ssa-pool-names.md) | **Nominal agreement. Literal converse false.** The pool avoids unused lock names that the scheduler tree may allocate. The differing exits agree under name restriction. | For one allocating thread, literal equality at all exits holds exactly when the machine state supports the entire lock domain. Two allocations can separate literal exits even from an empty table. |
| [Pool uniformity · #12642](../../ssa-local-divergence.md#directly-typed-standard-labels) | **Restricted on the standard heap.** An inner derivation of the projected round square gives full loop equality. A semantic pool square plus finite ghost alternatives in both rounds and the exit gives both directions of `DivAt`. | The latter preserves divergence at the specified observer state. It says nothing about infinitely many marked moves. A typed inhale can have infinitely many alternatives. The [general negative result](corrections.md#pool-uniformity) uses another machine. |
| [P4/T3, uniform representation · #12637](comparisons/contexts.md#uniform-representation-fails-in-the-parametric-calculus) | **False even for closed outcomes.** In a parametric model, one frame and three syntactic substitutions suffice. No single safe non-stopping program with holes preserves even the possibility of a return across all three. | This leaves the standard heap by itself separate. The soundness implication for derivable equations stands. The [P6 converse](concurrent.md#adequacy) has its own refutation. |
| [Parallel §§8.7–8, 9.4 · #12629, #12636](../../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) | **Restricted agreement.** `plain_implies_tracked` transfers an admissible triple forward for all initial known sets. `covered_iff` also reflects it with determinate gives and either no allocation or bounded hidden names at takes. `covered_plan` transports a registered plan. | Postconditions forget the final known set. [Completed handoff](../../../../Silmaril/SSA/RALockTranslation/README.md#what-crosses-a-release) transfers the same guarded heap and latest value. It requires the reserved view and a valid split. A triple alone supplies neither delivery nor progress. |
| [All initial known sets · #12647](../../../../Silmaril/SSA/RALockTranslation/README.md#allocation-before-acquisition) | **Unconditional transfer fails.** Allocate before taking a one-cell lock. The §8.8 post holds for all initial known sets but fails under §8.7 and local RA, even with a balanced plan. | The loan can contain a pointer to the new private cell. In a named execution an existing history protects its names from later binders. The uninterrupted read result uses that history. |
| [Named critical read · #12651](../../../../Silmaril/SSA/RALockTranslation/README.md#exact-outcomes-of-a-named-critical-read) | **Exact exits without interference.** With a free lock, any message at or beyond both input timestamps can supply the reply. Release leaves both views at their join with the message view. | Requires well-formed history and distinct keys. Either current view forces the latest message. `stale_lock` shows why the free bit alone is insufficient. |

### Comparisons of models and languages

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Freyd categories · #12658](../ssa-freyd-action.md) | **Both presentations over a fixed distributive base.** `roundTrip_eq` recovers the action exactly. `nativeEquivalence` and `comparisonEquiv` identify the native category up to isomorphism respecting its comparisons and pure functor. | `representable_iff` requires central tensor comparisons and preservation of finite coproducts. [Noncentral comparisons can fail](../ssa-freyd-action.md#limits) even for distributive models. This comparison adds no iteration operator. |
| [Model classes · #12633](../ssa-unconditional-consequence.md) | **Premise-free validity differs over Set.** Removing a repeated scan is valid in every strong Elgot monad on Set. An indexed Elgot Freyd model on Set separates the open terms. Their only impure construct is iteration. | Finite input restores this rewrite. On the [ideal background · #12624](../ssa-principal-consequence.md), any unconditional counterexample transfers to a monadic model on the same base and signature. |
| [RA and Dvir–Kammar–Lahav traces · #12631](comparisons/ra-release.md) | **Strict implication.** Exact framed refinement implies concrete and abstract trace inclusion for branching acquire reads followed by a reply-dependent finite list of release writes. Both converses fail, even hiding the final reader. | `one_packing_iff` quantifies over all admissible snapshots and starting views. A single compact clock packing at one state can miss a write. |
| [Alternating reads and writes · #12645](comparisons/ra-sequence.md) | **Exact characterization.** On all compatible finite histories, framed refinement is inclusion of uninterrupted evaluations preserving the complete final memory, view and result. Write-read elimination also holds under interruptions. | Arbitrary packing per snapshot no longer suffices. Pad by the implementation’s write budget. The implication from exact refinement to general interrupted inclusion remains open. |
| [Write-write elimination · #12653](comparisons/ra-overwrite.md) | **Valid in DKL abstract traces with Absorb.** The other nine rules together are insufficient. Concrete trace sets are disjoint. Pinned exact refinement fails even for identical payloads. | With at least one compatible part in the precondition, framed refinement of release lists forces the same ordered writes and result. The abstract law cannot justify deleting a history entry in that model. |
| [Let equations · #12640](../../../../Silmaril/Calculi/SSABridge/Dataflow/README.md) | **Preservation and reflection.** One normal form tests λ_iter, λ_lab and the specified native equations for open expressions, two-arm dispatch and seeded feedback. | LetCase covers the open interfaces. LetParIter requires pure operands at every fork for reflection. Effectful sharing matters. `Counter.separation` distinguishes parallel and serial execution. |
| [Nested indexed λSSA · #12644](../indexed-lambda-ssa-nested.md) | **Both directions at every depth.** Binary expansion preserves and reflects possible returns, faults, divergence, exact resumption traces and weak interaction trees. The candidate tests allow independent targets. | Literal inversion on canonical quotations. Arbitrary spellings invert modulo equal expansion. The operational theorems need no typing. Historical equation rules are a different test. |
| [Capturing MLIR · #12639](../mlir-ssa-ordered-captures.md) | **Proved for typed `SCF.IfWhile.Program`.** Pass captures explicitly. Compare the full ordered observations of the resulting λ_iter term. | This grammar fixes where captures can occur. [Arbitrarily nested grouped loops](../mlir-ssa-ordered-traces.md) use explicit inputs. Neither grammar includes arbitrary dialect invocation. |
| [Recursive MLIR captures · #12661](../mlir-ssa-recursive-captures.md) | **Both directions at arbitrary depth.** Close the recursive SCF blocks or quote them as isolated indexed MLIR terms. Test ordered observations of the lowered λ_iter program, including silent and productive infinite runs. | The quote/decode inverse uses the generated signature. `Indexed.satisfaction` and `presented_iff` compare observation sets in the packed model. A capture error can preserve the final result while changing the calls. |
| [Sail and source CSL · #12630](../../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md) | **Proved for split ranges.** An unlocked two-byte program has both source typings, exclusive claims and race freedom under both policies. Either write order reaches ordered readback after join when the addresses fit. | The source proof generates permissions for a certified fragment. A general mixed request handler need not have this certificate. |
| [Scheduled copy · #12646](../../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/Copy/README.md) | **Proved for any unrolled length.** A child copies the bound replies from a source range while its parent writes a separate byte. Every completed raw run preserves the frame and has the specified final bytes. | Exact encoding, visible owned bytes, disjoint ranges and an admissible start. `runs` constructs a witness at positive length with fitting addresses and a fresh child ID. |
| [Sail mixed accesses · #12627](../../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Limits/README.md) | **Negative outside the protection premises.** Aliasing a lock word can separate weak and SC results. An initially absent byte needs an earlier plain store before a successful access. | Actual prefixes can agree while an infeasible success offer causes full conflict UB. Raw handler errors, issue-time faults and failed comparisons have different tests. |

## Discard in the local heap monad

The last remark of `heap-monad.md` §4.3 concerns arrows **to the
separating unit**. In the pure slice, arrows preserve footprints and
the unit has empty footprint. The total local monad can relinquish
the owned cells. [`totalUnitIso`](../../../../Silmaril/SSA/HeapDiscard/Thms.lean)
identifies its computation object at the unit with the terminal family.
In the partial monad (§4.5) each footprint permits either relinquishing
the cells or bottom. An inhabitant of the source family witnesses that
the two arrows below differ.

```lean
module
import Silmaril.SSA.HeapDiscard.Thms

open Silmaril.SSA Silmaril.SSA.HeapSlice Silmaril.SSA.HeapLocal

example (X : HeapSlice.Obj ℕ) (x : X) (hx : X.fp x ≠ SSA.SepAlg.emp) :
    ¬ Nonempty (Hom X (HeapSlice.unit ℕ (SSA.Heap ℕ))) :=
  fun h => hx ((pure_discard_iff X).mp h x)

example (X : HeapSlice.Obj ℕ) (f : Hom X (T false (HeapSlice.unit ℕ (SSA.Heap ℕ)))) :
    f = discard false X := eq_discard f

example (X : HeapSlice.Obj ℕ) (x : X) :
    discard true X ≠ undefinedDiscard X := partial_discard_ne X x
```

## EEC† duality and purity

Krishnaswami's [purity remark](../../../../Silmaril/SSA/Krishnaswami/EEC/DualEqv/Defs.lean)
concerns the test on **syntax**. `Cmp.isPure_dc` preserves the test.
Here is the missing reverse-direction counterexample as a
[public theorem](../../../../Silmaril/SSA/CalculiTranslations/Purity.lean).
Apply a linear identity to an abort. Linear application fails the test.
Dualizing substitutes into the abort, which drops the application.
The value context contains the empty type. This gives no separating
runtime input and leaves [equational involution](comparisons/translations.md)
intact.

```lean
module
import Silmaril.SSA.CalculiTranslations.Thms

open SSA.EEC

example (S : SSA.Sig) (P : CTy S.Base) :
    ∃ t : Cmp S [.zero] (some P) P, t.isPure = false ∧ t.dc.isPure = true :=
  SSA.CalculiTranslations.dual_does_not_reflect_purity S P
```

## Check the public imports

Each row of [current-api.tsv](current-api.tsv) gives a test or a merged
proof PR number, the **one** import to use, a namespace and names relative
to it. For the numbered rows the two jobs `CI` and `lean / check on prove`
succeeded on the corresponding PR head. The earlier
[fixed revisions and kernel replay](checks.md) are separate.
In particular [#12595](https://github.com/hiloopai/silmaril-lean/pull/12595)
has a [later check on 17 unchanged files](https://github.com/hiloopai/silmaril-lean/actions/runs/49723108562/job/153171224249).
It has no successful ready-state proof job of its own.

Run the following from the repository root with the pinned toolchain and
Python 3. The first build includes the SQLite C and machine libraries.
Each test then starts a fresh Lean process. This catches missing exports
that an umbrella import or a previous example could mask. The script
checks transitive axioms of the selected declarations and named theorems
in the [three worked clients](clients.md) and [two native clients](acceptance.md).
It checks the partition of the 28 notes and runs the standalone
examples in the [syntax](../ssa-label-syntax.md), [region](../ssa-region-syntax.md),
[institution](../ssa-institution-atlas.md), [Freyd](../ssa-freyd-action.md)
and [recursive capture](../mlir-ssa-recursive-captures.md) guides,
as well as the [native and scheduler clients](#additions-to-the-comparison-in-12664)
and [rule and term-model clients](#rule-premises-and-counterexamples).
Four additional Lean files exercise [composition](../../../../tests/ssa/base-s7/Composition.lean),
[exchange](../../../../tests/ssa/base-s7/Commute.lean) and
the [implementation](../../../../Silmaril/SSA/ReplaceEndpoints/Examples.lean)
and [specification](../../../../Silmaril/SSA/ReplaceFailure/Examples.lean) of replacement.
The test uses the examples' own import lines. When moving the recursive
capture example with `#guard` into a `module` file, also add
`meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms`
to make the trace lists available at elaboration time.

```sh
lake env python3 - <<'PY'
from pathlib import Path
import csv, os, re, subprocess
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict

d = Path("docs/projects/compilers/ssa-v2")
last = defaultdict(int)
with (d / "sections.tsv").open() as f:
    intervals = list(csv.DictReader(f, delimiter="\t"))
for row in intervals:
    note = row["note"]
    assert last[note] + 1 == int(row["first"]) <= int(row["last"]), note
    last[note] = int(row["last"])
with (d / "files.tsv").open() as f:
    paths = {r["path"] for r in csv.DictReader(f, delimiter="\t") if r["work"] == "Notes"}
assert paths == {"notes/" + n + ".md" for n in last}
assert (len(last), len(intervals), sum(last.values())) == (28, 1009, 29356)
review = (d / "release.md").read_text().split("## Claims in the 28 notes")[1].split("### Checks")[0]
keys = [n for row in review.splitlines() if row.startswith("| `")
        for n in re.findall(r"`([^`]+)`", row.split("|")[1])]
assert sorted(keys) == sorted(last)

names = defaultdict(list)
with (d / "current-api.tsv").open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        names[row["import"]].extend(row["namespace"] + "." + n for n in row["names"].split())
blocks = {}
for mod, ns in names.items():
    assert ns and len(ns) == len(set(ns))
    blocks[mod] = "module\npublic import " + mod + "\n" + "".join(
        f"#check @{n}\n#print axioms {n}\n" for n in ns)
for page, count in [("clients", 3), ("current", 2), ("../ssa-label-syntax", 1),
                    ("../ssa-region-syntax", 2), ("../ssa-institution-atlas", 8),
                    ("../ssa-freyd-action", 1), ("../mlir-ssa-recursive-captures", 3),
                    ("acceptance", 2), ("comparisons/base-coarse-observe", 1),
                    ("../../../../Silmaril/Calculi/SSABridge/Reflection/README", 1),
                    ("../../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README", 1),
                    ("../../../../Silmaril/SSA/RALockRegistry/README", 1),
                    ("release", 2), ("sequential-acceptance", 1),
                    ("comparisons/base-root-beta", 1), ("comparisons/base-endpoints", 1),
                    ("comparisons/heap-ownership", 1), ("comparisons/base-fix-beta", 1),
                    ("../ssa-havoc-independence", 1), ("../ssa-havoc-outer", 1),
                    ("../../../../Silmaril/SSA/BaseRuleRepair/README", 1)]:
    examples = re.findall(r"^```lean\n(.*?)^```$", (d / (page + ".md")).read_text(), re.M | re.S)
    examples = [s for s in examples if re.search(r"^(?:public )?import ", s, re.M)]
    assert len(examples) == count, page
    for i, s in enumerate(examples):
        if page in ("clients", "acceptance"):
            ns = re.search(r"^namespace (\w+)", s, re.M)[1]
            for name in re.findall(r"^theorem (\w+)", s, re.M):
                s += f"\n#print axioms {ns}.{name}\n"
        blocks[f"{page}/{i}"] = s
for path in ["tests/ssa/base-s7/Composition.lean", "tests/ssa/base-s7/Commute.lean",
             "Silmaril/SSA/ReplaceEndpoints/Examples.lean", "Silmaril/SSA/ReplaceFailure/Examples.lean"]:
    blocks[path] = Path(path).read_text()
roots = sorted(set(re.findall(r"^(?:public )?import (Silmaril\.\S+)", "\n".join(blocks.values()), re.M)))
subprocess.run(["lake", "build", "--wfail", *["+" + m for m in roots]], check=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
def check(item):
    key, src = item
    result = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
                            input=src, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(key + "\n" + result.stdout)
    deps = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
    if key in names or key.startswith(("clients/", "acceptance/")) or "#print axioms" in src:
        total = len(deps) + result.stdout.count("does not depend on any axioms")
        assert total == src.count("#print axioms") > 0, key
    for entry in deps:
        assert {a.strip() for a in entry.split(",")} <= allowed, (key, entry)
    return key

assert (sum(map(len, names.values())), len(names), len(blocks) - len(names)) == (512, 128, 40)
with ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "1"))) as pool:
    for key in pool.map(check, blocks.items()):
        print(key, "OK")
print(sum(map(len, names.values())), "names,", len(names), "individual imports,",
      len(blocks) - len(names), "worked examples")
PY
```

To use multiple processes set `JOBS` in the environment. The expected
result for this version is **512 names, 128 individual imports, 40 worked
examples**. The check establishes visibility, elaboration and axiom
dependencies. For fresh kernel replay of the added theorems run

```sh
set -eu
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.LetIter.Thms
lake build --wfail +Silmaril.SSA.CalculiTranslations.Thms +$m
lake env leanchecker --fresh Silmaril.SSA.CalculiTranslations.Purity
lake env leanchecker --fresh $m
lake build --wfail +Silmaril.SSA.HavocValidity.Thms +Silmaril.SSA.BaseRuleRepair.Ungraded.Thms
lake env leanchecker --fresh Silmaril.SSA.HavocValidity.Thms
lake env leanchecker --fresh Silmaril.SSA.BaseRuleRepair.Ungraded.Thms
```

### Maintaining this guide

After a batch of proofs merges, pick a public main commit. Compare
quantifiers, judgments and observations with the cited note. Add the
decision here and a single-import row, then revise the
[release checklist](release.md#release-checklist) and run the examples.
Date the comparison separately from any larger kernel replay. A missing
premise or counterexample changes the decision even if the import still
works. Keep the three source indices and the notice fixed.
