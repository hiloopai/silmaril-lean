# Typed contexts in Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** wrote *ssa-v2*, including the concurrent calculus,
the tree and pool semantics and the original Lean proofs. This extension
uses revision `80df7eaef18731316a51ccf036a32b6eb662b033` with his permission.
See the [attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[guide to the original development and third-party sources](ssa-krishnaswami.md).
The pinned library is unchanged.

**Every typed region or label context denotes one program on semantic region
fillings.** Substitution preserves safety and the open-pool order. In the
standard model an inner region equation gives equal scheduler outcomes in
every typed region context, including divergence, and neither side faults.
The equation and the context may use `eq-effect`. There is no depth premise.

Import [`Silmaril.SSA.ContextHoles.Thms`](../../../Silmaril/SSA/ContextHoles/Thms.lean).
The interpreter and the inductive judgment are in
[`Defs`](../../../Silmaril/SSA/ContextHoles/Defs.lean).

## Applying the results

For the closed-program result, use `SSA.Std.CEq.out_closed_ctx_std_inner`
with the equation, the context derivation, membership in the context
precondition with token `obs(⊤, ∅)`, and a heap join. For an open program,
`SSA.Std.CEq.out_ctx_std_inner` takes an environment and allows any token.
Both statements use the pinned `out` of the scheduler after `Tree.forget`
and `St.init`. Blocked runs contribute no outcome. The `false` index of
the equation excludes the outer thread and lock laws. The programs themselves
can contain threads and locks.

The following names are in `SSA.Ref.ContextHoles`.

| Use | Declarations |
| --- | --- |
| Interpret a context, including all its binders | `eval`, `eval_plug`, `eval_ren`, `eval_smul` |
| Convert between the two filling interfaces | `Filling.ofTerm_toFill`, `image_toFill`, `Program.of_holed` |
| Get a certificate or compose through a certified region family | `covers`, `covers_comp` |
| Extract one program that agrees with plugging **every** syntactic region | `Covers.region`, `Covers.label` |
| Substitute arbitrary semantic fillings satisfying the pinned contract | `Program.safe`, `Program.le`, `Program.equiv` |
| Characterize refinement by tests in all typed region and label contexts | `le_iff_contextLe` |
| Get scheduler outcomes in a non-stopping program from typed equality at its hole | `Program.out_eq_of_teqAt` |

`SSA.Std.covers_std` discharges the model and subterm premises. In a
general model, `covers` asks for equivariance, no invention of names,
W1 (support of a join is the union), local actions, valid specifications
and safety of the rules used for the other subterms.
`SSA.Ref.CCtxDer.out_eq_of_teqAt_of` also needs a nonempty formula type.
`SSA.Ref.CCtxDer.out_eq_of_teqAt` obtains subterm safety using W2,
precision of locks and typed equality for valid instances of the axioms.

## Why the hole has two interfaces

In `notes/concurrent/model.md` §5.12 the region call reads an environment
γ. The pinned `regHoles` signature takes a pair `(γ, o)` because the
precondition and postcondition depend on the obligation token `o`.
The implementation of `regFill` ignores that token. After a return or loop
round the same code can be checked with a different set of obligations.

The new `Filling` takes just γ. Its image in the pinned signature is
**exactly** the equivariant, token-independent families (`image_toFill`).
The `Program.call` rule uses the token from the actual part. The theorem
`not_holed_wrong_token` rules out the shortcut of fixing an arbitrary
token in the pinned call. With precondition `obsA m O`, a legal pinned
filling can diverge at `obs m O` and stop at every other token. Calling it
at a different token violates the empty stop postcondition.

`Program.of_holed` embeds any pinned `Pool.Holed` derivation for `regTy`
by restricting its function to these families. Coverage uses the extended
judgment `Program`, with explicit resource framing and forgetting of
ghost names. We do not claim an inverse embedding into `Pool.Holed` on
unrestricted token-dependent fillings. The negative result only rules out
the specified wrong-token call. Reflection in `le_iff_contextLe` uses
the identity context and **open** pool observations. It does not establish
reflection from closed scheduler outcomes alone.

## Source correspondence

The claims are P4 and T3 in `notes/concurrent/theorems.md` and the
context rules in `notes/concurrent/equations.md` §4.4. Paths below are
relative to `lean/SSA/` at the pin.

- `Conc/Term.lean`, `Ctx.lean`, `Ren.lean` and `CtxRen.lean` supply
  the denotation, syntax and renaming conventions. The new interpreter
  follows all 28 context constructors. Its permutation proof adapts
  Krishnaswami’s proof for ordinary terms.
- `Conc/CtxTy.lean`, `CtxSound.lean`, `EqSem.lean`, `EqSemRen.lean`
  and `EqCong.lean` supply the 42 typing rules and congruence arguments.
  The new induction builds a program before either filling is chosen.
  Both positions of stoup binding, `fix` and `fork` are covered. The
  existential rule reindexes the filling by `renHole` and then forgets
  names introduced only by the witness.
- `Thread/PoolHoles.lean`, `Conc/EqPoolHoles.lean` and `Conc/EqPool.lean`
  supply the contract and the bind, loop, fork and frame arguments.
  The representation, restriction map, counterexample and order reflection
  are new. The judgment is inductive. Arbitrarily recursive trees where
  a child continues its parent’s loop require a separate P4 result.
- `Conc/EqTEqCtx.lean` and `Std/EqTEqCtx.lean` provide the earlier
  exit and bounded-depth results. The new proof uses
  [`SSA.Ref.poolBridgeT`](ssa-pool-bisim.md) at the hole, substitutes
  through the certified program, then applies `Pool.Equiv.out_closed`
  in both directions.

## Checking the unbounded case

The [regression](../../../Silmaril/Proofs/SSA/ContextHoles/Checks.lean)
constructs a closed `fixR` context. Each round creates and destroys a lock
on the empty resource. The region in the hole jumps to the next round.
The proof derives the equation removing a stoup binding, uses `eqEffectLab`
in the context derivation, exhibits the initial part, and applies closed
T3 for every ambient heap. `no_depth` proves that every finite truncation
changes the resulting tree. This is a statement about thread nodes in
the denotation, independent of scheduler fairness.

With the [repository prerequisites](../../development.md), run

```sh
make check CHECK_TARGETS="+Silmaril.SSA.ContextHoles.Thms +Silmaril.Proofs.SSA.ContextHoles.Checks"
lake env leanchecker --fresh Silmaril.Proofs.SSA.ContextHoles.Checks
```

In a Lean file importing the theorem header, inspect the proof dependencies
with `#print axioms SSA.Ref.ContextHoles.covers`,
`#print axioms SSA.Ref.ContextHoles.Program.le` and
`#print axioms SSA.Std.CEq.out_closed_ctx_std_inner`.
