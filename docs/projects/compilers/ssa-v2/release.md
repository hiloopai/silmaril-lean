# What the SSA release covers

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*. The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
The [current decisions](current.md) date the Silmaril comparisons.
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
| Compare the Let family and λSSA | [LetSeq, LetCase, LetIter and the three parallel forms](integration.md#let-family), [historical equations](../ssa-native-equations.md), [dataflow normal forms](../../../../Silmaril/Calculi/SSABridge/Dataflow/README.md). | Choose an equation theory, an execution test or a compiler image. The historical theories distinguish some categorically equal terms. Reflection for parallel dataflow uses pure fork operands. |
| Use finite arities, blocks, feedback and MLIR | [Ordered products and sums](../ssa-indexed-krishnaswami.md), [parallel lowering](../ssa-indexed-parallel-lower.md), [nested λSSA](../indexed-lambda-ssa-nested.md), [flat padding](../indexed-lambda-ssa-flat-faults.md), [ordered loops](../mlir-ssa-ordered-traces.md) and [captures](../mlir-ssa-ordered-captures.md). | Use a candidate equivalence to test an independently supplied target. Canonical spelling, the legal padding domain, effects before divergence and the permitted capture grammar matter. |
| Model memory, synchronization, allocation and bulk calls | [Sail selector](clients.md#choose-a-sail-model), [guarded calloc and futex client](clients.md#initialize-a-futex-word), [transferable byte permissions](../../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md). | SC, drained TSO and RA, both race policies, generic and recursive mutexes, atomic words, futex wait/wake/resume, allocator lifetimes and copy/move/fill have public APIs. [Mixed protocols](../../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/README.md) require their own invariants. |
| Give the SQLite library a typed instruction dialect and relate representations | [Dialect and checks by level](#sqlite-dialect). | Symbolic instruction coverage, translation of a typed function and verification of a deployed binary are distinct claims. |

**Availability.** No missing public import was found for these families.
This is a representative test of intended usage. It neither checks
every constructor in every extension nor turns a specification
parameter into a verified concrete implementation.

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
