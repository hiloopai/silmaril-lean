# Indexed lexical and ordinary SSA

**Neel Krishnaswami** wrote the source calculi in *λ_SSA, ordinary SSA,
and the label calculus*, `notes/ssa.md`, §§1–4, *ssa-v2* revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) records his permission
and the source tree. The binary rules build on Jad Ghalayini and Neel
Krishnaswami, [The Denotational Semantics of SSA](https://arxiv.org/abs/2411.09347v2).
The ordered extensions and comparisons here are new Silmaril work.
They make no corrections to the originals.

Use [SSA](../../../Silmaril/SSA/IndexedKrishnaswami/SSA.lean) for the
program API in `SSA.Indexed`. It builds on the
[indexed calculi](ssa-indexed-krishnaswami.md) and
[native equation institutions](ssa-equations.md).

## Two comparisons with different quotients

1. **Changing arities.** The raw tree and flat programs have structural
   expansion and quotation. Every binary term is recovered exactly.
   The new terms are identified only when their expanded syntax is equal.
   The signature equivalence, model categories, satisfaction and both
   sentence round trips are those of `expansionIso`, `quotationIso`
   and `changeDialect`, with `trees d` or `programs d` as the
   presentation. The binary evaluators are `Freyd.lexical` and
   `Freyd.program` in `Silmaril.SSA.CalculusInstitution`.
2. **Changing control-flow representation.** `Flat.region` nests a graph
   using its own dominance derivation. `Region.flat` strictifies a region,
   then erases it. This return translation uses the source's noncomputable
   choice of a dominance derivation. `Region.flat_region` and
   `Flat.region_flat` prove the round trips by the source's region
   equality. Graphs may differ in names, bindings and dominance trees.
   `Provable.nestingIso` compares institutions with **operands quotiented
   by provable equality of their lexical interpretations**. The translations
   on classes are `Provable.compare_graph` and `Provable.compare_tree`.
   `Provable.eval_graph` proves agreement with ordinary program semantics.
   `Provable.graph_eq_valid_iff` characterizes this coarser equality by
   validity over all small categorical backgrounds at the original signature.

Both comparisons leave the source and link on an imported equation intact.
The second is an isomorphism of room functors for any family of native Freyd
backgrounds. Neither comparison equates arbitrary raw graphs.

## Syntax and source correspondence

| New syntax | Binary target | Source |
| --- | --- | --- |
| `Region` with recursive where-blocks | `SSA.Rgn` | `lean/SSA/Lex/{Syntax,Back,Rules}.lean`, §§1–2 |
| `Atom`, `Exit`, `Block` | `SSA.Ord.Val`, `Tmr`, `Blk` | `lean/SSA/Ord/Syntax.lean`, §§3.1–3.2 |
| `Flat` with an interface and a checked tree | `SSA.Ord.WfProg` | `lean/SSA/Ord/{Dominance,Reg,Strict,Erase}.lean`, §§3–4 |

The source’s `Lex/Flat.lean` flattens *label records*. Whole ordinary
programs live in `Ord`. `Flat.expand_quote` recovers every `WfProg`,
including all blocks, parameters, bound names, parent function and typing
derivation. The indexed grammar requires the same all-blocks dominance
evidence as `WfProg`. It does not infer reachability or validate untyped
external graphs.

- `Lex.cases_inj` gives a strict let at the selected branch. The empty
  switch evaluates its input, then uses the derived `Rgn.abort`.
- Flat terminators have no let. The singleton switch binds its value
  through a case with an impossible right arm. `Ord.cases_rgn` proves
  agreement with the lexical switch at every arity. `Ord.cases_occ`
  characterizes **syntactic** jump-label occurrence exactly.
- [Coproduct reconstruction](../../../Silmaril/SSA/IndexedKrishnaswami/RegionElimination.lean)
  uses the source translation in `lean/SSA/Lex/{Syntax,Subst}.lean`.
  `Lex.cases_eta` specializes a region on each injected payload and
  recovers the strict let of the input. `Exit.arm` builds each restricted
  flat continuation using only ordinary values. `Exit.cases_eta` proves
  the resulting equality in the lexical interpretation. The input
  and jump interfaces are unchanged.
- `bindings`, `slot` and `field` support simultaneous product
  patterns. `Block.unpack` and `Region.unpack` elaborate into native
  lets. A three-field pattern binds the first field, the residual pair,
  then the last two fields. The telescope lists all four in that order.
  `Block.unpack_rgn` checks the two elaborations against each other.
- `Region.expand_subst` handles recursive blocks and arbitrary pure
  replacements. `AtomSubst` restricts ordinary replacements to ordinary
  values. `Exit.subst_rgn` and `Block.subst_rgn` commute with lexical
  interpretation by literal equality, preserving the jump interface and
  output telescope. These are local substitutions. Changing a global
  interface requires a corresponding dominance derivation.

## Translation validation

`iter_valid_iff`, `lab_valid_iff`, `tree_valid_iff` and
`flat_valid_iff` compare validity in all small categorical models with
derivability after expanding terms and inlining the vocabulary link.
This order matters when the link identifies instructions. `val_sound`
and `cmp_sound` give EEC† soundness under the source's purity condition.
The results give proof obligations for translation validation. They do
not decide derivability or establish equivalence with unrestricted MLIR.

## Check

```sh
lake --wfail build +Silmaril.SSA.IndexedKrishnaswami.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedKrishnaswami.SSA
make check CHECK_TARGETS=+Silmaril.SSA.IndexedKrishnaswami.Checks
```
