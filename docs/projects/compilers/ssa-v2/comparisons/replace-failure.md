# S7 · Why the specification typing must stay

**Neel Krishnaswami**, *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
New proofs for `notes/lab-assertions.md` §§1.1, 4.1, 4.10 and 6.1 (S7),
using the one-name `Der.replace` of `lean/SSA/Ref/Sound.lean`.

**Decision.** Under the written premises the two directions differ.
The [implementation typing](replace-endpoints.md) always follows.
The specification typing is independent, even with the separate caller
typing from §4.10 and a choice of any effect as in §4.1.

## Witness

Use the standard heap on natural-number names and standard predicate
grades. Section 1.1 lets the signature specify its actions.
[Weakening.specs](../../../../../Silmaril/SSA/BaseStructure/Weakening/Defs.lean)
changes only the allocation postcondition to allow the requested contents
or any pointer. Allocation itself still stores its input.
`Weakening.specs_valid` checks the contracts. The region axiom set is empty.

The [terms](../../../../../Silmaril/SSA/ReplaceFailure/Defs.lean) use
`P = F = Q = emp`, a unit producer and one hidden location. The written
rule allows the name to be absent from `Q`. The caller generates a pointer,
stores it in another cell, reads it back and frees that cell. At the
returned address it inhales a singleton, observes `⊤`, then exhales the
singleton. Finally it returns a fresh location. Its exit requires `emp`.

| [Public theorem](../../../../../Silmaril/SSA/ReplaceFailure/Thms.lean) | Evidence |
| --- | --- |
| `hidden_eq`, `noChoice`, `producer`, `caller`, `implementation` | Strictly exact empty resources, a unique unit result, total nonblocking producer, partial caller and composed implementation grade. |
| `body_ren`, `no_caller` | Renaming leaves the caller unchanged. With a location variable in scope, even one environment admitting the empty input precludes the required exit. |
| `no_statement`, `agree` | The whole specification fails to type in either mode at **every** region and exit grade. The two endpoints still agree on all frames. |

## Why the extra binder matters

In the name-free context, [nested replacement](../../../../../Silmaril/Proofs/SSA/ReplaceFailure/Trip.lean)
equates the stored pointer with a directly generated one in this caller.
At a permissive exit the temporary operation cancels. Grade transfer
from the unit return and read-only invariance then recover the empty exit.

Inside the specification, a location variable is in scope.
`Weakening.redirect_der` preserves derivations when allocation stores
that pointer instead. A frame occupying the address
[blocks the redirected inhale](../../../../../Silmaril/Proofs/SSA/ReplaceFailure/Collision.lean),
ruling out the read-only grade for the round trip. The final fresh result
also rules it out for the larger regions. An
[induction over all typing rules](../../../../../Silmaril/Proofs/SSA/ReplaceFailure/Necessary.lean)
shows that the unrestricted observation forces the exit to admit a
nonempty heap. Grade transfer cannot change that requirement.

This decides independence for general contracts in the base calculus.
It leaves the unrestricted specification direction for fixed `Std.specs`
undecided. The positive results for callers omitting replacement or
read-only invariance still apply.

[Clients](../../../../../Silmaril/SSA/ReplaceFailure/Examples.lean) import
only `Silmaril.SSA.ReplaceFailure.Thms`.

```sh
root=Silmaril.SSA.ReplaceFailure.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
