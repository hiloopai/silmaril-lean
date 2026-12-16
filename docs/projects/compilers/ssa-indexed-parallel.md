# Finite parallel binders in LetParIter

**Neel Krishnaswami** wrote *ssa-v2*. The source of the binary
parallel binder, its sequential image and the conditional equations is
*λ_lab with assertions: threads on separate parts*,
`notes/lab-assertions-par.md` §§1.1–1.4, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[authorship and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The indexed extension and proofs here are new Silmaril work. They leave
the pinned calculus unchanged.

Import [`Silmaril.SSA.IndexedParallel.Thms`](../../../Silmaril/SSA/IndexedParallel/Thms.lean).
Names below are in `Silmaril.SSA.IndexedParallel`.
The target is [native LetParIter](../logic/letpariter.md) and its
[exact equation institution](../logic/letpariter-institution.md).

## Using the binder

Choose an ordered family `X : Fin k → τ`. Supply `e i : Expr P Γ β (X i)`
for each field and a continuation `b : Expr P Γ (scope β X).2 B`.
The branches all see the original contexts. Only the continuation sees
the new slots. For named fields choose an enumeration `Fin k ≃ I` and
pull back the result types and expressions along it.

| Arity | `gather X e` | `letPar X e b` |
| --- | --- | --- |
| 0 | Unit | The original body |
| 1 | The unique branch | Native `let₁` |
| 2 | Native `par` | Native `let₂` on that fork |
| 3 or more | Right-nested `par` with no final unit | Destructure the head and packed tail, then unpack the tail |

`scope_length` counts the old and new slots. Field 0 is introduced
first. The last field is bound variable 0. `unpack` destructures a
value already computed. Its typed renaming skips the packed slot under
two fresh binders. It never runs a branch twice.
[`map_gather`, `map_unpack`, `map_letPar`](../../../Silmaril/SSA/IndexedParallel/Equations.lean)
commute with instruction relabelling on exact typing derivations.

## Equations and evaluation

`Related z` is native `LetParIter.Equiv z` on the stored derivations.
`gather_congr`, `unpack_congr` and `letPar_congr` lift this judgment.
`gather_swap` exchanges the first branch with the remaining block.
`gather_assoc` flattens the first two fields of a left-nested fork.
Both use native tuple programs to move the result coordinates.
`gather_unit_left` and `gather_unit_right` project away a pure unit.
`gather_serial` equates the fork to left-to-right `pair` when **every**
branch is syntactically pure at `z`. For model soundness take `z = ⊥`.

[Value equivalences](../../../Silmaril/SSA/IndexedParallel/Values.lean)
use the fixed native type model. `fields` decodes the result into a
dependent function. `slots` extends an environment by that function.
Their composition `frame` has an inverse recovering the original
environment and packed value. `fields_permute` specifies each coordinate
of a transported result.

[Evaluation theorems](../../../Silmaril/SSA/IndexedParallel/Semantics.lean)
identify `gather` after decoding with `fork`, which computes a flat tuple
using the chosen symmetric parallel pairing. `eval_letPar_flat` and
`evalShared_letPar` bind this computation once to the extended
environment. `eval_packed` compares the binder with a single `let₁`
followed by `unpack`. `sat_unpack_iff` reflects as well as preserves
equations of continuations because every flat environment is covered.
`eval_letPar_reduct` and `eval_letPar_hom` give the signature and strict
model morphism laws.

## Scope

A model fixes the value interpretation and supplies a lawful monad,
lawful Elgot iteration, symmetric parallel pairing and primitive
interpretations. These results concern independent computations with
ordered results. They do not identify parallel with arbitrary effectful
sequencing or license interchanging two effectful continuations.
Krishnaswami's refined regions, frame and locality premises, ghost
operations, scheduler traces and locks require separate comparisons.

```sh
lake build --wfail +Silmaril.SSA.IndexedParallel.Thms
make check CHECK_TARGETS='+Silmaril.SSA.IndexedParallel.Thms'
```
