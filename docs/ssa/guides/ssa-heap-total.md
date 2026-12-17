# Total rewrites on Neel Krishnaswami’s threaded heap

**One total typing suffices for S8 on the standard heap, for either
equation flag.** A compiler may apply any λ_lab equality, including
pure uniformity, to a totally typed real region or label. It can derive
the refined equation, keep the same total typing and effects on the
replacement, and rewrite a region hole in a typed threaded context.
There is no requirement to supply a second typing, a loop variant or
typings of intermediate programs.

Neel Krishnaswami wrote *ssa-v2*, its calculi, notes and original proofs.
The pin is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
This is a new Silmaril proof using the pinned rules without modifications.
It addresses `notes/concurrent/theorems.md` §6.1,
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-issues.md` issue 2.
It settles the two-total-typing question left by
[the heap cycle separation](ssa-heap-cycles.md).

## Contract and API

Use the [public header](../../../Silmaril/SSA/RestrictiveExits/Terminating/Thms.lean)
in `Silmaril.SSA.RestrictiveExits.Terminating`. Fix any infinite name
type with decidable equality. Use the pinned `Std.sig`, `thr`, `specs`,
`eff` and `ax`. Contexts, exit refinements and entry assertions are
arbitrary. The source proof is `LEqv` of two real `LTm`s. The refined
proofs are `CDer` on their embeddings.

| Declaration | What a client gets |
| --- | --- |
| `heap_reg`, `heap_lab` | Refined equality from one total typing. Choose `b = false` for inner equations or `b = true` for outer equations. |
| `same_reg`, `same_lab` | A total typing of the replacement with exactly the original grade or entry promises. |
| `heap_context` | The equation in a `CCtxDer` context, which can include thread and ghost syntax. Only the real hole needs a total typing. |
| `heap_reg_iff` | Existence of a total region typing at some grade iff there is an inductive precondition witness. |
| `heap_admission`, `total_lab` | Extract that witness from a total typing or reconstruct a total label typing with unconstrained effects. |
| `heap_lift`, `heap_stages` | Derive equality from the calculated inputs or certify feedback by a finite number of rounds. |
| `twp_equal`, `admitted_iff`, `Admitted.partial` | Generic domain laws, including the implication to the earlier partial precondition. |

For example, removing a dead block from a returning loop can change the
type of its feedback carrier. The two block layouts can still be equated
on the original precondition. The [client](../../../Silmaril/SSA/RestrictiveExits/Terminating/Examples.lean)
checks the short program by counting two visits, then transfers its
typing to the layout with a self-looping dead block.

## Why total typing works

The [inductive precondition](../../../Silmaril/SSA/RestrictiveExits/Terminating/Defs.lean)
`twp` uses the existing separation-logic action specification, including
its residual frame and a ghost value of sort `B` bounding excluded fresh
names. At feedback it takes the least fixed point. `Admitted` requires
all requested entries in all environments to belong to that calculation
for one sort `B`. The result for a ghost or thread constructor is
unconstrained. This convention is used in the typing induction only.
The characterization and rewrite theorems concern **embedded real code**.

1. A pure label selects an exit independently of the continuation.
   Pullback along that selection preserves the least fixed point of a
   commuting square. For the reverse inclusion, send a pre-fixed point
   across the selection by intersecting over each fiber, including empty
   fibers. This proves invariance along a full λ_lab proof before any
   refined comparisons are made.
2. Induction on a total typing gives admission. The variant rule uses
   well-founded induction. Equality-based effect transfer takes totality
   from its typing premise. The read-only invariant rule uses inner
   soundness and the [two-heap simulation](ssa-allocating-exits.md) to
   restore the exact initial resource at exits, even across temporary
   allocation.
3. Each standard action has only finitely many relevant result classes
   when a finite set of parameters is fixed. For allocation keep all
   names in that set and one fresh representative. The set includes the
   supports of the input, ghost, exclusion witness and residual frame.
   A read returns its ghost, choice has two results, and the other
   actions return unit. For a given result the post-resource is unique.
   A maximum over the representatives therefore bounds the stages
   needed for **all** compatible posts. This proves preservation of
   increasing unions of exit families with a common finite support,
   including through nested loops.
4. For a fixed environment the loop approximants share that support
   condition. Their union is the least fixed point. Store an input’s
   stage in the standard value sort, use the numeric payload as a
   natural-number rank and assign names rank zero. The order is
   equivariant and well-founded. A recursive jump goes to a smaller
   stage. The existentially quantified variant covers the whole
   calculated input. Different inputs may require different bounds.
5. The commuting square supplies the refined unfolding equation by
   induction on the equality proof. `fixUnique` gives the comparison
   on the calculated input. Separately, induction over renamed terms
   reconstructs total typings by `fixTotal`, even under additional
   variant binders. Inner equality restores the original promises by
   `eqEffectReg` and `eqEffectLab`.

## Boundaries

The [diverging scheduler example](ssa-heap-cycles.md) has two partial
typings and no inner equation on any inhabited input. Neither endpoint
has a total typing there. Totality of one would transfer to the padded
endpoint, contradicting `Cycles.padded_no_total`. This proof does not
decide whether unrestricted outer equations lift for two **partial**
typings. The [partial comparison](../ssa-v2/comparisons/partial-outer.md)
proves that both judgment forms face the same obstruction and that
an outer proof of this example needs a fork exchange as well as
a fork serialization. The total result gives no
decision procedure for finding a typing or a
computable global bound. The [counterexample for other specifications](ssa-total-exits.md)
explains why the choice of standard specifications matters.
The [operational characterization](../ssa-v2/comparisons/divergent-exits.md)
identifies the total domain exactly by unframed nondivergence on
the partial domain. [Two read-only grades](../ssa-v2/comparisons/read-only-exits.md)
also allow partial lifting when there are diverging runs.

## Source correspondence and checks

| [New proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Terminating) | Pinned material under `lean/SSA/` |
| --- | --- |
| `Transform`, `Semantic`, `Naturality` | `Lab/{Eqv,Fix}`, `Conc/Embed`, `Ref/Assn` |
| `Restoration`, `Extraction` | `Conc/{Rules,Sound}`, `Std/{Eff,Specs}` |
| `Compact`, `Continuity`, `Stages`, `Represent` | `Std/{Sig,Specs}`, `Ref/RulesTotal`, `Conc/Rules` |
| `Compose`, `Loop`, `Reduction`, `Rebuild` | `Conc/{Embed,Rules,CtxTy}`, `Lab/Fix` |

The structural proofs adapt the [partial lifting](ssa-uniform-exits.md)
in this topic. The existing internal action typing proof now accepts
either mode.

```sh
t=Silmaril.SSA.RestrictiveExits.Terminating.Examples
lake --wfail build +$t
cp Silmaril/SSA/RestrictiveExits/Terminating/Examples.lean /tmp/TotalHeap.lean
echo '#print axioms Silmaril.SSA.RestrictiveExits.Terminating.same_reg' >> /tmp/TotalHeap.lean
lake env lean -DwarningAsError=true -DautoImplicit=false /tmp/TotalHeap.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
```
