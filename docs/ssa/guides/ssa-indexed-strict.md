# Ordered products and sums in Neel Krishnaswami’s strict and ANF trees

Neel Krishnaswami’s *ssa-v2* defines ordinary SSA values, terminators,
administrative normal form (ANF), strict regions, normalization and
erasure. See the [public notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for permission, attribution and the source revision. The ordered tree
grammars, elimination proofs and institution comparisons here are new
Silmaril extensions. The binary port is unchanged.

Import [`Silmaril.SSA.IndexedKrishnaswami.Strict.Thms`](../../../Silmaril/SSA/IndexedKrishnaswami/Strict/Thms.lean).
Names below are in `SSA.Indexed`.

## Which comparison to use

| Purpose | Equality on operands | Public API |
| --- | --- | --- |
| Change arity notation in ANF | Identical expansion in `SSA.Ord.ARgn` | `AnfTree.binaryIso`, `AnfTree.dialectIso` |
| Change arity notation in strict SSA | Identical expansion in `SSA.Ord.SRgn` | `StrictTree.binaryIso`, `StrictTree.dialectIso` |
| Compare lexical, ANF, strict and checked flat programs | Provable equality in λ_lab after interpreting both as lexical regions | `Provable.anfIso`, `Provable.strictIso`, `Provable.flattenIso` |

The first two comparisons preserve every binary node, including the
declaration lists and the pure or effectful instruction at each let.
The last comparison permits moving code into fresh blocks and changing
the nesting of a program. It has a coarser quotient.

## Constructing a tree

Use `AnfTree d S Γ L` or `StrictTree d S Γ L` with a binary signature
S, input context Γ and exit context L. For an indexed signature P,
take `S = Profile.expand P`. The [arity and signature guide](ssa-indexed-krishnaswami.md)
describes `.binary`, `.unaryBinary`, `.indexed` and `.mixed`.
A `Form d n` witnesses the spelling of each node. Indices are
ordered, and each slot can have a different type.

Both grammars have value lets, pure and effectful instruction lets,
and an `.unpack` product pattern. All operands are `Atom`s,
including `.tuple` and `.tag`. An instruction must bind its result
before a subsequent expression can use it. These rules preserve
sequencing and allow no implicit effectful substitutions.

* ANF has `.br`, `.abort` with a continuation, `.cases` with
  **whole ANF subtrees** as arms, and `.wh` for mutually scoped labels.
* A strict block ends with `.tmr N τ W`. The terminator τ is an
  `Exit`. Its switch arms can only terminate. Each body in W is
  a strict tree in scope `N ++ L` with its own payload variable.
  Use `StrictTree.finish` for an empty group of local labels.
* For instruction-bearing branches, construct `AnfTree.cases`
  and apply `AnfTree.strict`. This uses Krishnaswami’s `ARgn.ssa`
  to arrange local blocks. `strict_cases_tag` proves the selected
  branch equation after this pass.

| Arity | Product pattern | ANF switch | Strict terminator switch |
| --- | --- | --- | --- |
| 0 | Bind unit | Bind the input and use a local label of empty payload type | Abort |
| 1 | Bind the value | Bind the payload | Case on a left injection with an impossible right arm |
| 2 | One pair let | Binary case | Binary case |
| 3 or more | Split the head and bind the residual product, then continue | Right-associated cases with branch-local weakening | Right-associated terminator cases |

The zero-arity sum has no tag. The empty switch works with no outer
exits. A singleton terminator introduces no block-level let. A
three-field pattern on A, B, C introduces A, B × C, B, C in that
order. `field X i` locates the original field in the newest-first
context. Tags select by position even when payload types coincide.

## Laws and validation

Both tree namespaces provide `expand_quote`, `split`, `subst_rgn`,
`unpack_rgn`, `unpack_tuple`, `unpack_eta`, `cases_tag` and
`cases_eta`. Substitution by ordinary atoms commutes exactly with
lexical interpretation. The β and η equations use `Rgn.Eqv`.
`NormalTree.fill_field`, `fill_old` and `repack_fill` account for
all the bindings, including residual products. The constructor and
eliminator may have different spellings.

`anfTrees` and `strictTrees` present the existing calculus languages.
For either, expansion after quotation is the identity. Quotation
after expansion returns the original *class* by
`Split.quote_expand_class`. Mixed binary spellings can be distinct raw
trees with equal expansion. In each namespace the institution API has
the following properties.

* `coInsIso` is an institution isomorphism over normalized signatures.
  `binaryIso` is natural over the equivalence `signatureEquivalence d`
  from raw profiles to binary signatures. Signature arrows substitute
  data types and map both kinds of instructions compatibly with their
  expanded profiles. `dialectIso` compares any two dialects.
* `equate` keeps the local vocabulary, link and judgment.
  `map_equate` composes links. `reduct` identifies the entire
  model functor with `Freyd.reduct`, including its action on arrows.
  For a family K of indexed Elgot Freyd structures on a common
  value category the arrows are iteration-preserving changes of
  representation transporting the primitive interpretation.
  `sat_iso` gives invariance along these isomorphisms.
* `sat_equate` tests equality of the interpreted lexical translations
  in the reduct. `AnfTree.sat_strict` preserves and reflects this
  test in each model. `valid_iff` characterizes validity in **all
  small categorical models** by native `LEqv` after inlining the
  link. This is a proof criterion, without a decision procedure.

For the coarser comparisons, `Provable.compare_anfTree`,
`compare_anf`, `compare_strict` and `compare_strictTree` compute the
operand maps on classes. `Flat.strictTree` uses the graph’s own checked
dominance derivation. `StrictTree.flat_strictTree` recovers the
same lexical region after erasure and nesting. Erasure and the
selection of quotient representatives use classical choice. No
isomorphism of raw trees across grammars, arbitrary CFGs or
unrestricted MLIR is asserted. See the [region guide](ssa-indexed-regions.md).

## Sources and checks

Krishnaswami, *ssa-v2*, `notes/ssa.md` §§1.4, 3–4 and
`lean/SSA/Ord/{Syntax,Strict,Erase}.lean`, building on J.-E. Ghalayini
and N. Krishnaswami, [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347),
Figures 24–25. The [client checks](../../../Silmaril/SSA/IndexedKrishnaswami/Strict/Checks.lean)
include a relational model that separates two instructions until a
signature map identifies them, in both presentations.

```sh
lake --wfail build +Silmaril.SSA.IndexedKrishnaswami.Strict.Checks
make check CHECK_TARGETS=+Silmaril.SSA.IndexedKrishnaswami.Strict.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedKrishnaswami.Strict.Checks
```
