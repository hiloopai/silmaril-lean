# Neel Krishnaswami’s strict SSA regions with the same blocks

Two strict regions can place a block under different parents and still
have the same ordinary SSA program. Given the correspondence between
labels and the types of the bindings, compare the **original blocks**
using program-wide names. Agreement is necessary and sufficient for a
typed reordering after shrinking. It implies equality of the lexical
regions in the theory inherited from the label calculus.

**Neel Krishnaswami** gave the argument and the original Lean theorems
in *λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md`
§§2.3, 2.5–2.6, 3.6, 4.2–4.3 and §5, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`f697b142814c7bf1989f7ff38edef72f3b6280c24ef7c3925564769dc761302b`.
See the [author and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).

The comparison, witness construction, syntactic strengthening of (H3),
three lexical derivations and examples below are new Silmaril proofs.
They extend the [pinned port](../../../Silmaril/SSA/Krishnaswami)
and address the [sequential coverage ledger](../ssa-v2/sequential.md#ordinary).
The port and its statements are unchanged.

## Using the comparison

Import [`Silmaril.SSA.SSAReorder.Thms`](../../../Silmaril/SSA/SSAReorder/Thms.lean).
The ordinary declarations below are in `SSA.Ord`. For strict regions
`β β' : SRgn S Γ L`, supply

1. A parameter-type-preserving permutation `f` from the labels of
   `β'` to those of `β`, its inverse `g` and both inverse laws.
2. A proof `hb` that the ordered binding telescopes agree at
   corresponding nodes, including main. For example, a sum injection
   on its own cannot determine the unused summand’s type.
3. A proof of `β.prog.SameBlocks β'.prog f hb`. This compares the
   instructions and terminators, including every variable and jump
   occurrence. It never compares parent functions or sets of
   available names.

After opening `SSA.Ord`, the calls are

```lean
let w := SRgn.reorderOfSameBlocks β β' f g fg gf hb hs
exact SRgn.eqv_of_reorder β β' w
```

`SRgn.eqv_of_sameBlocks` combines the two steps.
`SRgn.reorderOfSameBlocks_maps` certifies the specified permutation.
`SRgn.sameBlocks_iff_reorder` gives both directions, and
`SRgn.reorder_bijective` proves that each local use and jump map
is a bijection at each type, for **any** such reordering.

### Why the comparison works

The [definitions](../../../Silmaril/SSA/SSAReorder/Defs.lean) use the
port’s `GVar` and `GLab`. An external variable denotes an input, a
block parameter or a position in a particular block’s binding telescope.
A jump denotes a block or an exit. `Prog.named` and `Prog.namedAs`
rename ordinary syntax into the same two typed contexts. Inputs and
exits stay fixed. The block’s own parameter, intermediate let variables
and case payloads retain their local indices. The comparison uses
heterogeneous equality because the two entry and binding contexts may
be only propositionally equal.

- `STree.names_injective` propagates `Iface.Good` down the erasure
  tree. `GVar.index_injective` and `GLab.index_injective` show that
  the ambient indices distinguish names.
- `Prog.sameBlocks_exact_fv_iff` transports agreement through both
  restrictions in (R5). `Prog.exact_fv_exact` shows that thinning
  variables preserves exact jumps.
- `Blk.exists_ren_of_common` follows occurrences into the other block
  and uses `exists_NP` to construct the two local maps.
  `Blk.ren_inj` cancels the remaining renaming using partial inverses,
  even when the ambient context has extra types.
- `Prog.namedAs_of_embed` can discharge a single comparison by
  weakening directly between full contexts. `Prog.SameBlocks.fv_match`
  tests a necessary condition on the original free occurrences.

For arbitrary typed interfaces, `Prog.exists_reorder_of_sameBlocks`
and `Prog.reg_eqv_of_sameBlocks` require distinct names in the target’s
full use and jump contexts. This follows automatically for strict
erasures. Neither theorem requires reachability. The witness uses
classical choice, as do the port’s support enumerations. The API does
not search for the label permutation or decide lexical equality.

## Dominance and subtree agreement

These are the checks for §4.3. For the original files `lean/SSA/X/Y.lean`,
the corresponding header is `Silmaril.SSA.Krishnaswami.X.Y.Thms`.

| Claim | Krishnaswami’s declarations | Conditions and conclusion |
| --- | --- | --- |
| [(S1)–(S3)](../../../Silmaril/SSA/Krishnaswami/Ord/Sink/Thms.lean) | `Flow.IsSink.isDer`, `Flow.IsDer.exists_sink`, `Flow.IsDer.sink_domTree` | A sink moves a nonempty sibling group under a sibling. Jumps into the group must come from its subtrees or the receiving sibling’s subtree. With reachability, a different tree admits a sink toward the immediate-dominator tree. Finiteness gives a finite sequence. |
| [(H2)](../../../Silmaril/SSA/Krishnaswami/Lex/Lets/Thms.lean) | `SSA.Rgn.hoist`, `lvl_hoist`, `Iface.Der.reg_eqv_of_sink` | Moved blocks cannot refer to the crossed parameter, bindings or children left inside. Previously outer bodies cannot jump into the moved group. A valid step preserves inherited equality. |
| [(H3)](../../../Silmaril/SSA/Krishnaswami/Ord/RegRel/Thms.lean) | `Iface.RelAt.of_agree`, `Iface.Der.reg_eqv_of_same` | The port compares renamed regions in a common good context by inherited equality. |
| [(R3)](../../../Silmaril/SSA/Krishnaswami/Ord/R3/Thms.lean) | `Iface.Der.reg_eqv`, [`Iface.Der.reg_eqv_general`](../../../Silmaril/SSA/Krishnaswami/Ord/DC2/Thms.lean), [`Prog.Reorder.reg_eqv`](../../../Silmaril/SSA/Krishnaswami/Ord/Reorder/Thms.lean) | Reachable programs use sinks. Restriction to reachable blocks proves the general result. Pulling back a derivation extends it across a typed reordering. |

The new [syntactic (H3) proof](../../../Silmaril/SSA/SSAReorder/Subtree/Thms.lean)
follows Krishnaswami’s `lean/SSA/Ord/RegRel.lean`. In
`Iface.Der.rr_siblingPerm` the two parent functions agree on the
children of every node below and including the root of the compared
subtree. The surrounding contexts can differ. The maps into a common
good context preserve names. The result `SiblingPerm` records one
shared instruction block and inverse permutations of the children at
every level. The permutations also rename jumps in descendant blocks.
`Iface.Der.reg_siblingPerm` specializes to main over the same tree.
`SiblingPerm.eqv` then applies the port’s permutation law.
For the opposite normalization by hoisting, see [(H1)](ssa-nesting.md).

## Checked examples

Import [`Silmaril.SSA.SSAReorder.Examples.Thms`](../../../Silmaril/SSA/SSAReorder/Examples/Thms.lean).
In `SSA.Ord.ReorderExamples`, `ten_reorders`, `ten_different_trees`
and `ten_eqv` check the §3.6 chain with the §3.4 signature.
Main binds `n = ten ()`, `a` jumps to `b`, and `b` computes
`add (n,n)` and returns it. The two orders are `main{a{b{}}}` and
`main{b{},a{}}`.

A second chain uses different parameter types so the type lists also
differ. Main binds a copy of the input. Changing `b` to read the
original input rules out **every** typed reordering
(`changed_no_reorder`). Pure let beta still proves `changed_eqv`.
Thus reordering is sufficient for inherited equality. The converse
fails even for this small program.

## Lexical additions

The [lexical header](../../../Silmaril/SSA/SSAReorder/Lexical/Thms.lean)
uses the namespace `SSA`.

| Claim | New declarations and argument |
| --- | --- |
| §2.3 (E2c) from (E2b) | `Rgn.LSubst.ofRen` forwards each branch argument. `Rgn.lsubst_ofRen` identifies the resulting syntax, including recursive where-blocks. `Rgn.tr_ofRen` uses arrow eta on the record. `Rgn.tr_lren_of_lsubst` specializes `tr_lsubst`. The port itself uses `tr_lren` to prove `tr_lsubst`. |
| §2.6 (Fuse b′) | `Rgn.wh_fuse_b'` inserts dead copies in the other siblings by (DW), then applies (Fuse b). The outer body and siblings cannot jump to the inner group. The group is typed outside the distinguished parameter’s scope. |
| §2.6 alternative (DC1) | `LEqv.whFix_split_dead` presents the joint fix as a pair by (Pres) and uses (Dead) to identify its first projection. `LEqv.whFix_dc1_of_dead` restricts the record. `Rgn.wh_dc1_of_dead` removes the blocks from the region. Neither proof needs Bekić. |

Label lists prepend the new group. `Ren.appR` weakens into the extended
list and `Ren.assocInv` rebrackets it. For (DC1) the retained blocks
avoid the dropped labels. The region rule also requires the body to avoid
them. The dropped blocks may jump anywhere. The record theorem allows
the retained bodies to agree up to `LEqv` with weakened smaller bodies.

## References and verification

- Jad Elkhaleq Ghalayini and Neel Krishnaswami,
  [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
  Figure 13, equations 16–17 and §4.4, Lemmas 4.6–4.7. The equality
  proved here is Krishnaswami’s inherited `Rgn.Eqv`. Reflection into
  the paper’s presentation is a separate question.
- Roland Leißa and Johannes Griebler,
  [*SSA without Dominance for Higher-Order Programs*](https://arxiv.org/abs/2604.09961),
  §§3–4, for the nesting comparison in §3.6. The programs here are
  first-order.

From the repository root with the pinned toolchain, run

```bash
set -eo pipefail
lake --wfail build +Silmaril.Proofs.SSA.SSAReorder.Axioms
find Silmaril/{,Proofs/}SSA/SSAReorder -name '*.lean' |
  sed 's/\.lean$//; s|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -P2 -I{} env SILMARIL_REPLAY_MODULE={} \
    lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

The first command includes the examples and checks transitive axiom
dependencies against the [standard policy](../../../policy.toml). The
[kernel replay driver](../../projects/compiler-explorer.md#kernel-replay-driver)
checks each topic module separately on top of its imports.
