# Which primitives commute with removing a precise heap part?

**Read, changing write, free and binary choice all commute with removal
in the original outer calculus.** One derivation works at every heap
size. The program can use the primitive's actual response. Replacing
removal by havoc raises a further question about refilling the part.

[**Neel Krishnaswami**][notice] wrote *ssa-v2* and the original rules.
At `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/concurrent/equations.md` §§4.8 and 4.12 give the havoc and
thread laws. L1 in `notes/concurrent/theorems.md` concerns their meaning.
The [earlier comparison](havoc-derivations.md) explains which laws the
[original Lean table][table] supplies. Here the derivations, the temporary
cell construction and the reduction to a unit test are independent
Silmaril work. They use the original `CDer Std.specs Std.eff Std.ax`.

## The primitive equation

Write `X` for exhaling `Q` with the unit family, `A` for a primitive
call and `r` for its suffix. In [`SSA.UnboundedRemoval`][header],
`exchange` derives

```text
X (a ← A) (r a)  ≃  (a ← A) X (r a)
```

at flag `true`. Under the action binder, weaken `Q`. Assume infinite
names with decidable equality and determinacy of the unit family at
each environment. The input splits as `liftA Q ∗ liftA Pre ∗ F`.
Supply a partial typing of `r` at `liftA Post ∗ F.wk` with any
exits and grade. `Pre` and `Post` use the actual arguments and the
same specification witness. This suffix premise is stronger than
merely typing both endpoints. `typed` supplies the two typings even
for allocation. Only `exchange` excludes allocation.

The earlier [bounded proof](havoc-derivations.md#using-the-laws-of-threads)
transfers the part to the child. Here `producer` keeps it in the
parent, where its description can be an arbitrary precise heap
assertion. The child is local, totally typed, returns unit and has
a thread formula for each of its input and output. The [commute-local
derivation][commute] exchanges the two prefixes. Read uses its
specification witness. Free uses exchange of two precise exhales.
The write child gets a cell of arbitrary contents and returns it
with the new value. The argument may be any pure pair-valued term.

### Keeping the binary reply

Allocate a private cell in front of **both** terms. The child runs
choice and writes 0 or 1 there. It returns unit and promises ownership
of the cell with unspecified contents. A functional observation
decodes 1 as right and every other value as left. On either encoded
reply the observe law substitutes the original choice variable.

Move the whole producer past removal. To recover the second order,
move just the write back. In each order the observation can now be
eliminated, and write followed by free reduces to free. Move that
free to the front and cancel allocation against free. The allocation
itself never has to cross the removal. No premise requires the
suffix to ignore its reply.

## What remains for havoc

Let `I` inhale the same predicate, and write `H = X I`. The following
are equivalences of **derivability** at a single suffix typed on the
restored split `liftA Q.wk ∗ liftA Post ∗ F.wk`. The suffix and
binder weakenings are implicit in the table.

| Declaration | Wanted equation | Equivalent equation |
| --- | --- | --- |
| `commute_iff` | H A ≃ A H | X I A ≃ X A I |
| `past_iff` | H A H ≃ A H | H X A I ≃ X A I |

The common removal cannot simply be cancelled. In particular the
table applies to free too, for which [full exchange can fail](contexts.md#laws).
Exchange and absorption for arbitrary changing writes and choices
remain open. [Escaping allocation](havoc-allocation.md) needs a
different argument on unbounded inputs. These results also leave
[partial outer S8](partial-outer.md) open.

### Can the initial reset always be deleted?

`eraseTest Q true` asks whether `H X return () ≃ X return ()` is
derivable from exactly `liftA Q` with exit `emp`. By `erase_iff`
this single test is equivalent to deletion for every frame and
partially typed suffix. `past_of_erase` then gives absorption for
all four primitives. `cell_test` discharges the test for a named
cell of arbitrary contents.

* **Meaning.** `erase_semantics` gives typed comparison and open
  pool equality on every precise owned part. The proof uses
  Krishnaswami's moving-frame result in
  `lean/SSA/Par/GhostAlongHavoc.lean`. It asserts no literal tree
  equality.
* **Derivability.** `no_eraseTest` excludes the unit test at both
  flags for the precise [free counterexample][free]. A proof could
  be framed and followed by free and refill. By the second row it
  would derive the already refuted free-absorption schema. The
  negative result concerns deletion in isolation. It does not
  refute the second row with a particular write or choice suffix.

Unlike the [unowned exhale test](heap-ownership.md), the initial
predicate here is inhabited and is exactly the predicate removed.

## Reproduce

The [clients][client] use only public headers. `unbounded` fixes
the chain root at 0 and the write key at 1 and admits every positive
chain size. `changing` writes 1 over 0. `choice` returns the binary
response. `both_orders` supplies typings with arbitrary frames.
`owned_removal` packages inhabitance, both typings, both semantic
comparisons and failure of the equation at either flag.

```lean
module
import Silmaril.SSA.UnboundedRemoval.Thms

#check SSA.UnboundedRemoval.exchange
#check SSA.UnboundedRemoval.past_iff
#check SSA.UnboundedRemoval.erase_semantics
#check SSA.UnboundedRemoval.no_eraseTest
```

```sh
t=Silmaril.SSA.UnboundedRemoval.Thms
lake build --wfail "+$t" +Silmaril.SSA.HavocDerivations.Boundary.Thms
d=.lake/build/lib/lean/tests/ssa
mkdir -p "$d"
lake env lean -DautoImplicit=false -DwarningAsError=true \
  -o "$d/UnboundedRemoval.olean" tests/ssa/UnboundedRemoval.lean
lake env leanchecker --fresh tests.ssa.UnboundedRemoval
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 UnboundedRemoval
make check CHECK_TARGETS="+$t"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[header]: ../../../../Silmaril/SSA/UnboundedRemoval/Thms.lean
[table]: ../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[commute]: ../../../../Silmaril/SSA/ThreadLaws/Commute/Thms.lean
[free]: havoc-derivations.md#free-absorption-is-independent
[client]: ../../../../tests/ssa/UnboundedRemoval.lean
