# MLIR control flow and Neel Krishnaswami’s SSA

**Neel Krishnaswami** developed the ordinary, lexical and label calculi
and their relational semantics in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The translations from
MLIR, institution comparisons and validator here are new Silmaril work.
They leave the source definitions and proofs unchanged.
[Source notice](../../../NOTICES/KrishnaswamiSSA/README.md)

## Supported graphs

The input is the library’s [Basic CF](../../../Silmaril/SSA/MLIR/CF/Basic/Defs.lean).
It models [`cf.br` and `cf.cond_br`](https://mlir.llvm.org/docs/Dialects/ControlFlowDialect/),
a return boundary, and pure single-result operation bindings on positive-width
signless words. An edge carries any ordered list of operands. A block can read
its parameters and the invariant entry arguments. Other live values must travel
on edges. The entry is outside the finite label table. Cycles, unused blocks,
nontermination, empty interfaces, and repeated parameter types are allowed.

The observation is the relation of inputs to all possible finite returns.
It hides the number of blocks executed. The theorem for the native λSSA
target also rules out other labels and malformed returned values. This is a
statement about the library’s typed ASTs and the induced relational model.
It supplies no guarantee for a text parser, an external MLIR implementation,
poison, traps, memory, or arbitrary native instructions.

[Pure multi-result expressions and ordered effects](mlir-ssa.md) have
separate interfaces. In particular, `CF.run_eq` compares ordered
computations without allowing duplication or permutation of effects.

## Construction and proof

Names below are in `Silmaril.MLIRSSA.CF`.

| API | Correspondence |
| --- | --- |
| [`lower`, `lower_eval`](../../../Silmaril/SSA/MLIRSSA/CF/Blocks/Thms.lean) | Basic CF to `SSA.Ord.Blk`. Each producer binds once. The extra pure test maps the low bit of `i1` to left for true and right for false. Both arms skip the administrative binders. |
| [`payloadEquiv`, `replyEquiv`](../../../Silmaril/SSA/MLIRSSA/CF/Blocks/Thms.lean) | Product packets and label tags have two-sided inverses. Each label keeps its position even when its type is repeated. |
| [`layout_eq_packet`, `indexedFrames`, `binaryExits`](../../../Silmaril/SSA/MLIRSSA/CF/Enumeration/Thms.lean) | A word list has the shared `Fin n` layout. Lexical records put label zero on the right and terminate in the empty type. Decoding relates them to an unpadded ordered sum of packets plus an external result. |
| `Relabel.graphs`, `Relabel.run` | Given a type-preserving enumeration or permutation of names, the graphs are literally recoverable and execution agrees at every fuel. The order of operands is unchanged. |
| [`lexical_returns`, `ordinary_iff`](../../../Silmaril/SSA/MLIRSSA/CF/Graph/Thms.lean) | A lexical `where` closes the block table. Record projection and concatenation identify the selected successor. Induction on relational iteration and induction on fuel give the two implications. Strictification followed by erasure produces a flat `WfProg` with a dominance derivation. |
| [`native_typed`, `native_returns`, `diverges_iff`](../../../Silmaril/Calculi/MLIRSSA/CF/Thms.lean) | The existing label-record compiler exposes the external return at native exit zero. Exhaustion at every MLIR fuel is equivalent to the absence of finite native returns. This does not assert coinductive native divergence. |

The initial packet is captured by the lexical where-block. A successor unpacks
its edge packet separately, then constructs references for parameters followed
by captures. The ordinary target uses the source’s strictification and choice
of a dominance derivation. It is noncomputable and need not preserve the CFG’s
block count, labels, or administrative bindings.

## Institutions and validation

The [comparison](../../../Silmaril/Calculi/MLIRSSA/CF/Institution/Thms.lean)
uses the [equations with explicit signature maps](ssa-equations.md). A
signature is the typed alphabet `MLIR.Pure.OpSignature`. A signature map
acts on each operand/result profile. A model supplies any total deterministic
evaluator of that alphabet. Model categories are discrete and reduct
precomposes symbol interpretations. The SSA models use the same vocabulary
and evaluator, with a fixed additional test and fixed word carriers.

* `Presentation.comorphism` preserves and reflects satisfaction of raw MLIR
  equations in each of the lexical, flat and λSSA languages. It supplies no
  inverse on all raw SSA programs.
* `class_eq` identifies exactly the graphs with identical finite-return
  relations for **every** evaluator. `Classes` represents this quotient by
  the image of the compiled codes’ actual observations. The two graphs may
  use different block tables. No graph representative is retained.
  `classEquiv_compile`, `iso` and `institutions` give literal round trips
  on these classes and natural isomorphisms for every pair of presentations.
  Signature and model equivalences are identities. Local equation links remain
  explicit, even when they identify symbols.
* `validate_eqv` and `validate_reorder` turn a region equation or a
  permutation of strict blocks with exact free interfaces into a proof about
  MLIR returns. These certificates can cover divergent graphs.
* [`Scalar.compare` and `Scalar.fromSource`](../../../Silmaril/Calculi/MLIRSSA/CF/Scalar/Thms.lean)
  connect the existing scalar-loop MLIR and Sea-of-Nodes institutions.
  `Scalar.satisfaction` covers both equality in the partial interpreter and
  universal termination. The matched model uses the existing arithmetic and
  comparison evaluator. Its embedded Basic CFG cannot produce an assertion abort.

### Executable check for small word interfaces

[`Validation.check g ev h ew n m`](../../../Silmaril/SSA/MLIRSSA/CF/Validation/Thms.lean)
enumerates all input bit patterns without materializing a table. The two
graphs can use different alphabets, labels and block budgets. Acceptance
requires both runs to return the same tuple for every input. On exhaustion or
mismatch the answer is false. Rejection alone does not establish inequivalence.

`check_iff` gives the exact acceptance criterion. `sound` removes the fuel
bounds using uniqueness of the result in the existing partial CF interpreter.
[`native_checked` and `checked`](../../../Silmaril/Calculi/MLIRSSA/CF/Validation.lean)
transport a certificate to compiled programs. Time grows exponentially with
the total number of input bits. Use symbolic certificates for large interfaces.

## Sources and checks

Krishnaswami’s *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §§2.2, 3.1, 4.1–4.3 and
`lean/SSA/{Lex/Syntax,Lab/Record,Model/Rel,Ord/Reg,Ord/Strict,Ord/Erase,Ord/Reorder}.lean`
supply the translations, iteration relation and block reordering theorem.
The native language follows [Ghalayini and Krishnaswami](https://arxiv.org/abs/2411.09347v2).
The [SSABridge label model](../../../Silmaril/Calculi/SSABridge/LabelModel/Thms.lean)
relates typed jump tags to native exits.

```sh
lake build --wfail +Silmaril.Calculi.MLIRSSA.CF.Checks
lake env leanchecker --fresh Silmaril.Calculi.MLIRSSA.CF.Checks
```

[Regressions](../../../Silmaril/Calculi/MLIRSSA/CF/Checks.lean) cover a taken
and an untaken edge with identical profiles, reversed arguments, invariant
captures, modular addition, a zero-argument self-loop, an empty return, and
elimination of a forwarding block. The checker rejects a wrong permutation
and simultaneous fuel exhaustion.

## Indexed and mixed SSA

The [indexed graph extension](mlir-ssa-cf-indexed.md) gives literal
expansion theorems, fixed-sort signature and packed-model equivalences,
linked satisfaction in Krishnaswami's institutions and validation across
all four spelling profiles.

For graphs with the same label table, the
[block transfer checker](mlir-ssa-cf-indexed.md#validating-a-graph-outside-basic-cf)
compares each block independently of fuel. It also accepts candidates
for the switch/assert and ordered multi-result runners.
