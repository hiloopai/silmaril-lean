# Resource typings of CAS choice

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §6 at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, proposes implementing
`flip` with two competing compare-and-swap operations. See the
[original pin and third-party credits][notice], the
[run-order calculus](../krishnaswami-run-order.md) and the
[atomic erasure release](../krishnaswami-atomic-erasure.md).
The resource derivations here are new Silmaril proofs using his rules.

**Both programs type at the same hole, even at a child's obligation level.**
The [context that separates full histories](cas-choice.md) also types
there. The [worked client][client] checks the typings with no region axioms
and shows exactly which observation distinguishes the programs.

The [typed context comparison](cas-typed-context.md) proves projected
agreement at the initial main-thread obligation, classifies the child
positions and removes ghost instructions under both typings.

## The judgment

Import [`Silmaril.SSA.CASChoiceTyping.Thms`][api]. In
`SSA.CASChoiceTyping`, `Typed P Ax F φ r` abbreviates the released
`SSA.RunOrder.Ref.CDerOn` region judgment. It has empty value context,
partial mode, input assertion `F`, and stoup `.arr τ F.wk φ`.
The postcondition requires the input assertion again regardless of
the returned value. The program effect is weakened to `Fx.none`,
which promises none of read-only, determinism or nonblocking. The
continuation effect `φ` and axiom family `Ax` are arbitrary. The
proofs use no region axiom, `roInv` or equality-to-effect rule.

| [Source terms][terms] | Derivations | Signature |
| --- | --- | --- |
| `number`, `pick` | `number_der`, `pick_der` | The released `iThr`. The primitive returns 1 on the left and 2 on the right. |
| `flipCas`, `primitive (tested A)` | `flipCas_der`, `primitive_der` | Adds one pure test for 1 to return a Boolean. |
| `contend P num ret` | `contend_der` | Any equivariant pure signature in `CASChoice.Pure`, with a correct numeral constructor and any pure return expression. |

[`specs`][defs] retains every field of Krishnaswami's `aSpecs`.
`effects` reindexes his `aEff` from `lean/SSA/RA/Atomic/StageEff.lean`
and reuses its laws for the fields mentioning source syntax.
`specs_standard` and `effects_standard` hold by definitional equality.
The two Boolean terms need the pure test because the original signature
has only pointers and numerals as pure primitives.

## Why the frame survives

1. Atomic allocation of 0 deposits the counter protocol, which is empty
   at each numeral. `token_split` identifies the whole token with the
   separating product of two halves. `tok_precise` proves that a part of
   a fixed whole determines even the hidden initial timestamp.
2. Each [child][child] gets a half token and its own obligation at level
   zero. On success the old and new deposits are empty. On failure there
   is no exchange. Both branches return the same half and an obligation.
3. The [parent][parent] retains `F` beside the two handles. It joins in
   source order, recovers both halves, unshares and frees the ordinary
   cell. A name result of unshare has an impossible counter deposit.

The typing does not assert that exactly one CAS wins or constrain the
result to 1 or 2. The [scheduler proof](cas-choice.md) separately supplies
those facts and progress for the isolated prefix. A partial judgment alone
gives no termination or fairness guarantee.

## What a typed observer sees

[`publish_der`][publish] types `CASChoice.publish` by `CCtxDer`
with the common hole stoup at `φ = Fx.none`. Its final assertion
`kept F` owns one extra ordinary zero cell beside `F`. Take `F` to
be `obsA` at level ⊤ with no locks. The empty initial heap satisfies it.
`CASChoice.publish_ne` distinguishes physical histories even modulo
private-name restriction. `CASContinuation.publish_same` equates the
result and last-value heap, faults, divergence and deadlock for this
very context.

This refutes contextual equality of full physical outputs with genuine
endpoint and context typings. It leaves the [projected comparison](cas-continuation.md)
in place. Projecting final memory does not delete ghost instructions.
Neither the typings nor this counterexample derive a syntactic equation
or settle substitution in arbitrary child positions at that projection.

## Reproduce

```sh
set -e
api=Silmaril.SSA.CASChoiceTyping.Thms
make check CHECK_TARGETS="+$api +Silmaril.SSA.CASContinuation.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-choice-typing/Choice.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASChoiceTyping
lake env leanchecker --fresh "$api"
```

The audit checks every new module and its transitive dependencies.
Zero counts imported source topics in the upstream directory layout.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[client]: ../../../../tests/ssa/cas-choice-typing/Choice.lean
[api]: ../../../../Silmaril/SSA/CASChoiceTyping/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASChoiceTyping/Defs.lean
[terms]: ../../../../Silmaril/SSA/CASChoice/Defs.lean
[child]: ../../../../Silmaril/Proofs/SSA/CASChoiceTyping/Child.lean
[parent]: ../../../../Silmaril/Proofs/SSA/CASChoiceTyping/Contend.lean
[publish]: ../../../../Silmaril/SSA/CASChoiceTyping/Publish/Thms.lean
