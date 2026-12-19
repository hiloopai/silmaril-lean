# Binary label meet on rooted heaps

In [Neel Krishnaswami’s *ssa-v2*][notice], base §4.11 and theory §1.9
claim that two equations of the same labels at the same exits imply
the equation at the meet of their entry records. At an arrow, meet
takes the **union** of the two heap predicates.

**Distinct terminal numbers suffice.** Suppose that at each input one
can choose a root such that following pointers in any heap on the left
reaches 0, and in any heap on the right reaches 1. Then the two
equations imply the union equation, even for paths of unbounded length.
For arbitrary predicates and a single location argument in empty
context, the result is an **exact reduction to one remaining equation**.
Unrestricted meet and [existential hiding][hiding] remain open.

These are independent Silmaril proofs using the [released base
calculus][rules] at `80df7eaef18731316a51ccf036a32b6eb662b033`.
[EqAt][basis] is finite derivability in `Ref.Der` at one arrow with
grade `.none`. It uses the standard heap with infinitely many decidable
names, the five `Std.specs` contracts, the empty region axiom table
and `HeapTypicality.effects`. The labels, exits and premise proofs
are unrestricted. No new inference rule is used.

For the **unrooted** 0/1 singletons, see [binary meet for handler
chains](handler-chains.md). That proof checks the label derivations
and can build a third middle label at the union.

## Which heaps still need a proof?

Use the [definitions][defs] and [theorems][api] in `SSA.RootedMeet`.
For each input δ (environment **and argument**), form
`D = (RecordBasis.unknown P Q).sat δ`. This keeps the minimal
heaps of the joint domain and drops inputs whose argument adds
no names to the environment.

1. Two heaps in D share an edge if they can be framed to the same
   whole. Equivalently, they agree wherever both are allocated.
2. Keep w if there are r and q in D with edges w–r and r–q and
   **exactly one** of w and q belongs to P. A heap in both P and Q
   counts on the P side. Repetitions are allowed.

If δ supports at most one name, `core_at_iff` identifies this test
with membership in [the original residual domain][basis].
If this holds wherever D is inhabited, `meet_iff` reduces the union
equation to **one derivation on the entire selected domain**.
For a location argument alone, D is just the joint basis
(`meet_loc_iff`). Only the number of compatibility edges is bounded.
The test can quantify over infinitely many heaps.

## Why two edges suffice

`Below x r p` requires p to preserve every allocated cell reachable
from x in r. It permits p to extend a dangling pointer. Along any
finite path of compatible heaps, at every root x there is an
**admitted** heap below both endpoints. The proof keeps the shorter
rooted prefix as it extends the path. Each cell stores at most one
pointer, so compatible prefixes cannot branch.

Conversely, if permutations fixing x preserve D, one renaming of
this heap makes it compatible with both endpoints. It fixes the
root and **every reachable name**, even an unallocated pointer
target, and moves all other keys away from both domains
(`move_common_prefix`, `path_iff_two`). For an unknown input
with at most one supported name, the old environment has empty
support. [Renaming the argument][ambiguity] supplies the ambiguity
required by `RecordBasis.core` on every mixed component.

## When no further equation is needed

`meet_of_separates` works for any number of names. For each exclusive
pair in D, find a root with no admitted common prefix. A path would
supply such a prefix, so the [no-crossing rule][crossing] applies.
`separates_iff` gives the converse for absence of crossings when
one name supports the input. This characterizes a property of the
domains. Labels can be equal even when there is a crossing.

`meet_of_numerals` lets the root and the two distinct numbers vary
with δ. Any admitted prefix would itself reach one of the two
numbers. Both endpoints would then reach that same number, which
is impossible. The final addresses can differ. For a location
argument, `terminal N n` uses that argument as the root and allows
extra cells. `meet_terminal` also handles equal numbers by subsumption.

```lean
module
import Silmaril.SSA.RootedMeet.Thms

open SSA SSA.Ref SSA.Std SSA.RecordBasis SSA.RootedMeet

example {l : sig.LTy} {L : LTyR (model ℕ) [] l}
    {t u : RTm (model ℕ) [] l (.lab (.arr (.base .loc)))}
    (left : EqAt L t u (terminal ℕ 0)) (right : EqAt L t u (terminal ℕ 1)) :
    EqAt L t u ((terminal ℕ 0).or (terminal ℕ 1)) :=
  meet_terminal left right
```

## Examples and limits

The [clients][clients] include chains of every length, a cycle,
a dangling pointer beside a conflicting cell, and a closed projection
equation obtained from the two premises. The projection also follows
directly by the product law.

The [limit tests][limits] distinguish three cases.

- `Sharp.sharp` needs two edges even at one location argument. The
  left heap owns 0 at the root. To reach the right heap owning 1
  there, pass through a left heap owning 0 elsewhere.
- `Two.misses_core` shows why the input bound matters. With argument
  (0, 1), each heap owns two cells including at least one of those keys.
  The endpoints store two zeros or two ones at the named keys.
  Three edges connect them, but no admitted heap agrees with both.
  Assign only the all-ones endpoint to the right. The all-zeros heap
  belongs to the core and fails the two-edge test.
- `unrooted` retains the **whole** union when each predicate specifies
  a single cell at an arbitrary address containing 0 or 1. The
  [existing selector obstruction][example] still applies.

None of these examples exhibits an underivable union equation.

## Reproduce

Run in Bash from the repository root with the pinned toolchain.
The [audit][audit] checks owners, proof references and transitive
axioms and replays the library and clients in fresh kernels with
both import orders.

```bash
set -eu
m=Silmaril.SSA.RootedMeet.Thms
b=Silmaril.SSA.RecordBasis.Example.Thms
e=Silmaril.SSA.EntryRetractions.Thms
t=tests/ssa/rooted-meet
make check CHECK_TARGETS="+$m +$b +$e"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DwarningAsError=true)
  for c in Clients Limits; do
    lake env lean "${flags[@]}" -o "$tmp/$t/$c.olean" "$t/$c.lean"
    for order in "$m $e $b" "$b $e $m"; do
      { echo module
        for name in $order; do echo "import $name"; done
        sed '/^module$/d; /^import /d' "$t/$c.lean"
      } >"$tmp/Order.lean"
      lake env lean "${flags[@]}" "$tmp/Order.lean"
    done
  done
  lake env lean "${flags[@]}" --run "$t/Audit.lean"
  for name in "$m" 'tests.ssa.«rooted-meet».Clients' 'tests.ssa.«rooted-meet».Limits'; do
    lake env leanchecker --fresh "$name"
  done
)
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[hiding]: label-cuts.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[basis]: ../../../../Silmaril/SSA/RecordBasis/README.md
[defs]: ../../../../Silmaril/SSA/RootedMeet/Defs.lean
[api]: ../../../../Silmaril/SSA/RootedMeet/Thms.lean
[ambiguity]: ../../../../Silmaril/SSA/EntryRetractions/Thms.lean
[crossing]: ../../../../Silmaril/SSA/RecordObstruction/Thms.lean
[example]: ../../../../Silmaril/SSA/RecordBasis/Example/Thms.lean
[clients]: ../../../../tests/ssa/rooted-meet/Clients.lean
[limits]: ../../../../tests/ssa/rooted-meet/Limits.lean
[audit]: ../../../../tests/ssa/rooted-meet/Audit.lean
