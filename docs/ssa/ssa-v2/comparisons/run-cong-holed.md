# Substitution in SC programs typed on runs

[Neel Krishnaswami][notice] proposes retyping programs and their holes
on runs in *ssa-v2*, `notes/concurrent/refinement.md` §4.15, row 6,
at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`. His stage 1
[grammar][old] and [order of fillings][order] correspond to
`lean/SSA/SC/Thread/PoolHoles.lean` and `PoolHolesR.lean`.
The [new grammar][defs] adapts his rules. The [validity][proof] and
[substitution][comparison] proofs are Silmaril contributions dated
17 December 2026.

**Pointwise refinement of typed fillings is preserved by substitution
(P4).** `SSA.Pool.HoledRuns.leR_runs` gives the five-clause SC order
of the two filled trees. `equivR_runs` gives both directions. In
addition, `validRuns` preserves both declared posts for each filling.
The initially known names must include the common support of the fillings.

For substitution into a **syntactic** hole, see
[Krishnaswami’s generic context typing and congruence](../krishnaswami-lift-generic.md).
That theorem types the subterms beside the hole in the partial mode.

## Contracts and scope

| [Public API][api] | Meaning |
| --- | --- |
| `Pool.Fill.HasRuns` | At each hole, argument and precondition part, the filling has the hole's indexed return post and empty principal stop post whenever the argument, part and filling names are known. The filling has uniform support. |
| `Pool.HoledRuns` | A program made from a fixed valid tree, a framed hole, bind, fork, a loop or consequence. |
| `Pool.HoledRuns.validRuns` | The filled program has its exact return post `Q` and stop post `Sp`. |
| `Pool.HoledRuns.leR_runs`, `leR_above_runs` | From `Fill.LeR`, obtain `LeR` at `Sp` or any pointwise larger stop post. |
| `Pool.HoledRuns.equivR_runs` | From `Fill.EquivR`, obtain `EquivR` at `Sp`. |
| `Designated.Ref.regFill_hasRuns_iff` | The region hole has its type at empty support exactly when `(scRuns T).ValidReg L r P` holds. Use `hv.has_runs` in the forward construction. |
| `Designated.Ref.regFill_leR_iff` | At this hole, `Fill.LeR` is equivalent to `RunEffects.RegLe r r' P`. Use `hle.leR_runs` to pass from regions to fillings. |
| `RunEffects.RegLe.holed_runs` | Substitute a region refinement directly. Only the upper region needs a separate partial typing. |
| `Designated.SC.PoolRelRuns.Reg.holed_runs` | Substitute a region equation from the [stage 2 interface][interface]. Both trees satisfy the exact posts of the program and are mutually refining. |

Names in the table are relative to `SSA`. For validity and comparison
of the whole program the world satisfies W1, the machine has persistent actions, is
equivariant and invents no names, and formula satisfaction is equivariant.
The two region equivalences need none of these five laws. The incoming
obligation token has empty support, so the hole argument and the
environment require exactly the same names.

For general holes both fillings have `Fill.HasRuns`. The order alone
uses an unrestricted return post. The type supplies the information
needed at a later call or a loop back edge. For the region hole the
post is independent of the knowledge index, so [partial validity
descends][lower] from the upper region to the lower one.

The grammar keeps the original side conditions. Bind has a growing
intermediate post and stop post. Fork checks both branches at a fresh
handle and every admissible resource split, with a precise child precondition.
The loop has a growing invariant and an empty stop post. Consequence
can give a program a nonmonotone outer post. These rules describe
a class of semantic programs. They do not give representation of all
[syntactic contexts](contexts.md), establish all the laws required by
`Sat`, or prove soundness of arbitrary equation derivations (T2).

## Why the exit post need not grow

The released [loop rule][loop] requires a growing return post.
The original grammar asks for growth of the loop invariant only.
For a post `Q`, define `RunCong.Holed.stablePost Q D` by testing
membership in `Q L` for **every** finite `L ⊇ D`. This post grows
with `D` and implies `Q D`.

Under W1, `Pool.ValidRuns.stablePost` strengthens a triple to this
post without changing the stop post. At a reachable return, replay
the prefix in an [extended observer][observer] and add a quiet move
learning the extra names. The pool and outbox stay fixed. W1 ensures
that the support of the whole heap is already known. Validity against
this observer tests the *same* result at the larger index.

`Pool.ValidRuns.dagger_of_body` uses the strengthening on the exit
branch, keeps the original invariant on the back edge, applies the
released loop rule and weakens back to `Q`. This general validity
lemma needs no growth of the exit, invariant or stop post. It makes
no claim about termination.

## How substitution keeps all five observations

The proof follows the six rules. A fixed tree compares to itself. At a
hole, [frame the comparison](run-cong-frame.md) and weaken the empty
stop post. For bind, [Krishnaswami’s rule][bind] at `952b94c2`
changes the continuation after a prefix
valid at the intermediate post. The resulting order certifies the
mixed tree with the old prefix and the new continuation. This supplies
one validity premise of `LeRet.bind_left`. The fully substituted
program supplies the other. Transitivity completes this case.

For a fork, validity supplies both nodes and induction compares
the child and parent separately. In a loop the body triples can
forget the exit post while keeping the feedback invariant. The
[Silmaril iteration congruence][iter] `LeRet.dagger_of_body_runs`
then compares the entire loops,
including infinite runs. It accepts even a nongrowing invariant.
Krishnaswami proves the growing-invariant theorem in
`lean/SSA/SC/Thread/PoolLeRLoopRuns.lean` at
`5681a2c5c2862dfde90b9e54086289850220bc8f`. His §4.15 still lists
row 6 as open at that revision. Consequence uses `LeR.stop_mono` directly.
The stage 1 comparison asks that the outer stop post grow with the
known names. This additional premise disappears in stage 2.

The [order][ler] includes ends, finite coverage, divergence at an
observer state, infinitely marked runs and reachable deadlock. P4
needs neither a nonblocking hypothesis nor a depth bound. It provides
the substitution step for typed pool equations.

To change the feedback labels themselves, use Krishnaswami’s
[name-preserving loop rule on runs](krishnaswami-fix-unif-runs.md).

## From a region comparison to closed observations

For the public contextual order, the embedding of threadwise tests and
a fork/join example, see [Contextual refinement with typings on runs](run-contexts.md).

The [contextual client][contexts] starts at the semantic conclusion
needed from (T2). Take a region order `r ≤ r'` at the precondition
and a partial typing of `r'`. Close the program with empty principal
stop post, initially empty tokens and any compatible heap frame.
Under W1, locality, equivariance and no invention for the underlying
machine, (P4) and [row 7's (P6)](run-cong-closed.md) give fault-free
inclusion of ordinary scheduler outcomes.

For the two-way case the client takes `PoolRelRuns.Reg L r r' P`
and I0 (`I.mach.step a w ≠ some ∅` for every action and heap).
The equation supplies both typings and both orders. The client
proves **equality of `outPlus` and
absence of faults on both sides**, with no support bound on the
heap frame. The context can still deadlock. The comparison includes
this possibility. The client consumes a semantic equation and leaves
the proof of the equation from the calculus's rules to (T2).

## Reproduce

The [single-import client][client] exercises a framed hole, a loop
with an arbitrary outer stop post and the region bridge using only
the upper typing. It also shows that a post forbidding knowledge of one
name rules out every observable return. The [audit][audit] checks
ownership and transitive axioms, including private proofs. Its
separate structural-safety check stops at the bodies of Krishnaswami's
base rules for `ret` and `⊥`. Those use safety to prove validity of
these fixed trees. No proof recovers structural safety for a supplied
filling, prefix or loop body.

```sh
m=Silmaril.SSA.RunCong.Holed.Thms
c=Silmaril.SSA.RunCong.Closed.Thms
t=tests/ssa/run-cong-holed
lake build --wfail "+$m" "+$c"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Contexts.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[old]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/PoolHoles/Defs.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolHolesR/Defs.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Holed/Defs.lean
[api]: ../../../../Silmaril/SSA/RunCong/Holed/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunCong/Holed/Validity.lean
[comparison]: ../../../../Silmaril/Proofs/SSA/RunCong/Holed/Comparison.lean
[bind]: ../../../../Silmaril/SSA/RunCong/Bind/Thms.lean
[iter]: ../../../../Silmaril/SSA/RunCong/Iter/Thms.lean
[interface]: ../../../../Silmaril/SSA/RunCong/Interface/Thms.lean
[lower]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/SafetyRuns/Thms.lean
[ler]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[loop]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolValidLoop/Thms.lean
[observer]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Names.lean
[client]: ../../../../tests/ssa/run-cong-holed/Client.lean
[contexts]: ../../../../tests/ssa/run-cong-holed/Contexts.lean
[audit]: ../../../../tests/ssa/run-cong-holed/Audit.lean
