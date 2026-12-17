# Filling SC programs typed on runs

[Neel Krishnaswami][notice] proposes retyping programs and their holes
on runs in *ssa-v2*, `notes/concurrent/refinement.md` §4.15, row 6,
at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`. His stage 1
[grammar][old] and [order of fillings][order] correspond to
`lean/SSA/SC/Thread/PoolHoles.lean` and `PoolHolesR.lean`.
The [new grammar][defs] adapts his rules. The [proofs][proof]
are Silmaril contributions dated 17 December 2026.

**Filling a well-typed program preserves both declared posts.**
`SSA.Pool.HoledRuns.validRuns` takes a certificate for the program,
one typing of the filling and inclusion of its support in the initially
known names. It gives `Pool.ValidRuns` of the substituted tree.
This is the typing part of row 6. Comparing two substitutions also
requires congruence of sequencing and iteration on runs.

## Contracts and scope

| [Public API][api] | Meaning |
| --- | --- |
| `Pool.Fill.HasRuns` | At each hole, argument and precondition part, the filling has the hole's indexed return post and empty principal stop post whenever the argument, part and filling names are known. The filling has uniform support. |
| `Pool.HoledRuns` | A program made from a fixed valid tree, a framed hole, bind, fork, a loop or consequence. |
| `Pool.HoledRuns.validRuns` | The filled program has its exact return post `Q` and stop post `Sp`. |
| `Designated.Ref.regFill_hasRuns_iff` | The region hole has its type at empty support exactly when `(scRuns T).ValidReg L r P` holds. Use `hv.has_runs` in the forward construction. |
| `Designated.Ref.regFill_leR_iff` | At this hole, `Fill.LeR` is equivalent to `RunEffects.RegLe r r' P`. Use `hle.leR_runs` to pass from regions to fillings. |

Names in the table are relative to `SSA`. For validity of the whole
program the world satisfies W1, the machine has persistent actions, is
equivariant and invents no names, and formula satisfaction is equivariant.
The two region equivalences need none of these five laws. The incoming
obligation token has empty support, so the hole argument and the
environment require exactly the same names.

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

## Reproduce

The [single-import client][client] exercises a framed hole and the
region bridge. It also shows that a post forbidding knowledge of one
name rules out every observable return. The [audit][audit] checks
ownership and transitive axioms, including private proofs. Its
separate structural-safety check stops at the bodies of Krishnaswami's
base rules for `ret` and `⊥`. Those use safety to prove validity of
these fixed trees. No proof recovers structural safety for a supplied
filling, prefix or loop body.

```sh
m=Silmaril.SSA.RunCong.Holed.Thms
t=tests/ssa/run-cong-holed
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Client.lean"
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
[loop]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolValidLoop/Thms.lean
[observer]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Names.lean
[client]: ../../../../tests/ssa/run-cong-holed/Client.lean
[audit]: ../../../../tests/ssa/run-cong-holed/Audit.lean
