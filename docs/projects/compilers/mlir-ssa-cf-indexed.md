# Indexed MLIR control flow and Neel Krishnaswami’s SSA

**Neel Krishnaswami** developed the lexical, ordinary and label calculi
in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See *λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md`
§§2.2, 3.1, 4.1–4.3, `lean/SSA/{Lex,Ord}/Syntax.lean`,
`lean/SSA/Model/Rel.lean` and the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The native calculus follows [Jad Ghalayini and Neel Krishnaswami](https://arxiv.org/abs/2411.09347v2).
The CF compiler and proofs below are new Silmaril work. They leave the
source calculi unchanged.

The [Basic CF bridge](mlir-ssa-cf.md) specifies the runner, block
arguments, invariant entry scope, exit tags and finite-return observation.
This extension uses the [indexed MLIR packet layouts](ssa-indexed-mlir.md),
[tree and flat syntax](ssa-indexed-regions.md) and
[indexed native λSSA](indexed-lambda-ssa.md). Names below are relative
to `Silmaril.MLIRSSA.CF`.

## What expands literally

[Indexed.emit](../../../Silmaril/SSA/MLIRSSA/CF/Indexed/Defs.lean)
takes a spelling for every arity. A call, edge or return uses a single
tuple in the order of the MLIR operands. Each occurrence has its own
slot. Every instruction binds once. A conditional maps the tested bit to
a two-way sum and selects one arm. The where-table retains the original
successor positions, including cycles and identical parameter profiles.

- `Indexed.arguments_expand`, `body_expand`, `successor_expand` and
  `emit_expand` prove equality with the binary compiler at each stage.
  Arity zero expands to unit, one to the field itself and two to a pair.
  Larger tuples associate to the right. Only a packet of bound
  variables is split. The `Fin n` enumeration does not reorder
  instructions. Label permutations use `Relabel.run`.
- `Indexed.tree` uses direct indexed tuples for the indexed and mixed
  profiles. The mixed layout uses ordinary nodes at zero and two.
  Binary and unary/binary profiles quote binary syntax. `Indexed.flat`
  strictifies and erases the tree, then quotes the blocks with the
  original dominance evidence. Native λSSA quotes the label compiler’s
  code. These quotations may use nested pairs even when a wider node
  is available. Strict erasure is noncomputable.
- `Indexed.Target.expand_compile` covers all three targets and all
  four profiles. `validate_expansion` checks an arbitrary candidate
  against the expanded reference. `Indexed.validate_provable` also
  accepts a tree-to-flat certificate in the source region equational
  theory. Both rules can apply to nonterminating graphs.

## Which equations have inverses

Use `Presentation.forms d t` with `t` equal to `.tree`, `.flat` or
`.lambdaSSA`. Two different quotients serve different purposes.

| Domain | Invertible comparison |
| --- | --- |
| All indexed SSA code at a CF boundary, modulo identical binary expansion | [Indexed.Target.syntaxIso](../../../Silmaril/Calculi/MLIRSSA/CF/Institution/Spelling.lean) compares each target to its own binary syntax. `normalizeCoHom` accepts raw syntax. `lower_commutes` proves equality of the two paths from a raw MLIR equation. |
| MLIR graphs and their compiled images, modulo equal finite returns in **every** word model | `Presentation.iso` and `institutions` compare any two presentations. `class_eq` characterizes the quotient. `comorphism` also translates raw MLIR equations. `Validation.checked`, `Scalar.compare` and `Scalar.fromSource` take the new presentations directly. |

## Signatures, models and linked satisfaction

[WordSignature.equivalence](../../../Silmaril/SSA/MLIRSSA/CF/Signature/Thms.lean)
compares typed MLIR alphabets to the category of packed SSA signatures
of the form `vocab O`, with **all** SSA maps fixing word sorts.
`layout_injective` recovers the argument list from the atomic leaves.
The extra test is the only symbol with a sum result. Thus
`toWordMap_bijective` recovers a unique alphabet map, even when it
identifies symbols. This argument depends on the atomic word sorts and
the unpadded packet shape.

[Packed.modelsIso](../../../Silmaril/Calculi/MLIRSSA/CF/WordModel/Thms.lean)
compares independent total functions on packed operands with MLIR
evaluators, naturally on discrete categories. `interp_op` recovers the
supplied primitive on every packet. `Packed.forward` and `backward`
lift the comparison of finite-return equations along the signature
equivalence. `forward_backward` and `backward_forward` establish the
two natural round trips, including the sentence and model maps.

`lexicalSentence_map`, `ordinarySentence_map` and `restrict_interp`
show compatibility with composition of a local link and model reduct.
`lexical_sat`, `ordinary_sat`, `Indexed.tree_sat` and `Indexed.flat_sat`
compare satisfaction in the [calculus institutions](ssa-equations.md)
at the induced word model. The proof uses surjectivity on the whole
packed input and output, including the empty interface.

## Boundaries and checks

Basic CF has single-result operations, multi-argument edges and multiple
return values. Its only internal branch choice is two-way.
[Pure multi-result symbols](ssa-indexed-mlir.md) and
[ordered monadic bodies](mlir-ssa.md#control-flow) use separate APIs.
The isomorphisms do not identify all raw graphs or all raw
spellings. They do not cover arbitrary semantic backgrounds, changes
of word carriers, effect permutations or external MLIR runtimes.

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.MLIRSSA.CF.Checks
lake env leanchecker --fresh Silmaril.Calculi.MLIRSSA.CF.Checks
```

The [regressions](../../../Silmaril/Calculi/MLIRSSA/CF/Checks.lean)
include a three-field edge with a repeated byte and a one-bit field,
mixed spelling of a self-loop, validation of forwarding-block
elimination across two presentations, and a noninjective symbol map.
