# When can a precise havoc cross allocation?

In the original concurrent heap calculus, **one incoming cell is the exact
limit for the inner equation** when the program returns the fresh address.
This holds separately for exchange and absorption. The predicate can refill
a heap of any size. At the outer flag, even two cells already give a
[derivation using thread laws](havoc-derivations.md#allocation-and-changes-of-footprint).

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, states both laws as
rules in `notes/concurrent/equations.md` §4.8. L1 in
`notes/concurrent/theorems.md` and `proofs-laws.md` concerns their
semantic validity. His [concurrent calculus][law] leaves these two schemas
to the signature. The [standard table][table] supplies twelve heap laws.
The independence proof here is new to Silmaril. It concerns deriving
the schemas from that table. Both remain valid in the
[original semantics](havoc-allocation.md#what-the-pin-asserts).
The later [guarded SC equations](guarded-equations.md) and
[shared atomic allocation rule](protocols-1e57f9a6.md) have different hypotheses.

## Use the criterion

Let `H` exhale and then inhale a precise heap predicate `Q`. Let `A`
allocate a cell with contents `w` and bind its address `x`.
Weaken `Q` under the binder. Each program below returns `x`.

| `Placement` | Program | Compared with |
| --- | --- | --- |
| `.before` | H A return x | A H return x |
| `.both` | H A H return x | A H return x |

Use [`SSA.HavocDepth`][header] with the unmodified
`CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)` and flag `false`.
Names are infinite with decidable equality. Precision means determinacy
of the family of `Q` weakened by a unit binder.

* **`response_iff`** fixes an entry predicate `P` entailing `Q`.
  At `liftA P`, with the return contract requiring `Q ∗ (x ↦ w)`,
  derivability is equivalent to every heap in `P` having size at most
  one, at every environment. Empty and unsatisfiable inputs are included.
* **`response_bound`** gives the obstruction at a single input, even
  with a weaker return contract. Exhibit an admitted concurrent part
  whose heap splits as a `Q`-heap of size at least two and any remainder.
  Only determinacy at that environment is needed.
* **`suffix_iff`** fixes a remainder `F` and a concurrent input `R`
  entailing `liftA Q ∗ F`. The equation holds for **all** suffixes
  partially typed at `liftA (Q ∗ (x ↦ w)) ∗ F` iff `R` entails
  `liftA (upToSize Q 1) ∗ F`. The split typing is an extra hypothesis
  beyond §4.1's endpoint convention. The negative result already uses
  a suffix meeting it and endpoints with the same partial typing.
* **`private_iff`** tests the expanded terms under a common `new x`
  at `liftA Q`. Compare [`open_iff`](havoc-allocation.md#why-the-binder-matters),
  where exposing `x` lowers the limit to zero.

## A two-cell example

The [client][client] uses a chain rooted at the only parameter.
One admissible input has a pointer from the root to another cell
containing zero. The allocation also stores zero. The remainder is
empty. The refill may choose any nonempty chain from the root.

`Client.typed` checks all three endpoints, including the return
contract. `Client.inner` computes the criterion for an input bound
`n` as `n ≤ 1`. At two, `no_inner_exchange` and `no_inner_past`
refute the respective judgments. `outer` proves both for every fixed
`n`. `agreement` gives open-pool equality on unbounded inputs.

## Why the test works

The [proof][proof] extends Silmaril's [framed test for inner equations][cycles].
It keeps the physical heap, growing sets of known names and exact
replies. It passes an auxiliary natural-number counter for each
address through label applications and feedback. An inhale increments
the counters selected by the transferred domain. An exhale decrements
them, stopping at zero.

| Cells transferred in one step | Counters selected |
| --- | --- |
| None | None |
| One | Only that cell's key |
| Two or more | Every key |

Allocation increments its returned key. Free decrements its argument.
The counter changes for independent primitive actions commute.
For any domain, increment followed by decrement cancels. Determinacy
makes this cancellation available even when a predicate permits
different footprints. The joint induction in `Rules.lean` checks
every original typing and inner equation, including effect transfer,
fixed-point uniqueness and read-only laws. A read-only return must
preserve the counters. The test signals at thread and lock nodes and
uses one branch of choice. Intermediate syntax is unrestricted.

Start at zero and examine the counter at the returned key. A leading
bulk removal leaves it at zero. Allocation then contributes one. In
the opposite order the bulk removal consumes that one. With two
resets the intermediate refill and its removal cancel even across
the increment, since increments commute. Matching the address and
final heap forces the same last refill by heap cancellation, so its
contribution cannot hide the difference. The test need never name
the fresh address at entry.

This is an invariant of **inner proofs**. The counters are absent
from the real heap. [Two outer tests](havoc-outer.md) prove that
moving allocation past a larger reset requires both fork cancellation
and fork motion on a token-free input. The [outer problem](havoc-allocation.md#limits-of-a-countermodel)
asks for one derivation on unbounded inputs. The test cannot refute it.
Changing writes and scheduler choice remain separate questions.
[Free absorption](havoc-derivations.md#free-absorption-is-independent)
has a different counterexample at both flags.

## Reproduce

```lean
module
import Silmaril.SSA.RestrictiveExits.HavocDepth.Thms

#check SSA.HavocDepth.response_iff
#check SSA.HavocDepth.suffix_iff
#check SSA.HavocDepth.private_iff
```

```sh
t=Silmaril.SSA.RestrictiveExits.HavocDepth.Thms
make check CHECK_TARGETS="+$t +Silmaril.SSA.HavocAllocation.Tests"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/HavocDepth.lean
lake env leanchecker --fresh "$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: ../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean
[table]: ../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[header]: ../../../../Silmaril/SSA/RestrictiveExits/HavocDepth/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/HavocDepth
[cycles]: ../../guides/ssa-heap-cycles.md
[client]: ../../../../tests/ssa/HavocDepth.lean
