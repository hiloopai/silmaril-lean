# Curried Lem recursion with separate list clauses

Use `Recursion.Spine.Mutual` for a group such as the one below. Each
function splits a list at its own argument position. Only the list has
to shrink. Other arguments can change, and their binders can differ
between clauses.

```ocaml
import Flags
val left : forall 'a. bool -> list 'a -> bool
val right : forall 'a. list 'a -> bool -> bool
let rec left r (x :: xs) = right xs (Flags.turn r)
and right [] flag = flag
and left b [] = b
and right (x :: tl) k = left k tl
```

## Link and recover the source

After parsing and `Standard.prepare`, use [`adapter p`][adapter] and
pass its hooks to `Elaboration.linkFilesWith`. `extend p std base`
adds the same rule to a policy containing Standard. The adapter keeps
a successful joined single-function fold with its saved body. Groups
with only unary heads stay with the ordinary installer.

[`Written.bundle p`][read] combines the new installer reader with the
ordinary recursive reader and the reader for saved folds. Use
`Bundle.readerWith` at the Standard component of the union. The
[tests][tests] also compose `Bundle.librarySites` to cover termination
requests. For a larger policy, `Written.reader` takes a site-local
selector for the other rules. `Written.selector` permits ordinary
recovery outside the curried groups. Inclusion licenses installation.
Recovery additionally rules out an unrelated policy issuing the same
assignment at this site.

The [source rule][source] retains each name's stable subsequence of
the original bindings. It requires one empty and one nonempty clause
per name, identical arity within the pair, and simple, distinct
binders elsewhere. [`Pair.first_eq`][selection] identifies the first
matching original row for every list, including when the cons row
comes first. `Written.covered` accounts for every occurrence in the
group. `Reading.operand` identifies the tree at each Whole index
with the original RHS subtree, with its lexical scope and type.
`Spine.Clauses.Written.Operand.lowers` applies to that subtree.

## Equations and termination

- [`Origin.Equations`][source] interprets the two source trees with
  arbitrary candidate functions at the shared type assignment. Fix
  the predecessor's data and list operations to their standard models
  and require realization of the scoped expression handlers at each
  assignment. The designated runtime satisfies these hypotheses.
- [`Origin.base_eq` and `Origin.step_eq`][selection] show that the
  empty branch is independent of all peers, and the nonempty branch
  needs agreement only at the matched tail, for **all** remaining
  arguments. The [checker][guard] tracks applications up to the
  selected column and shifts peer and tail slots together under a
  lambda. A fresh binder with the tail's spelling cannot justify
  descent. Construction and uniqueness follow by list induction.
- [`Origin.unique` and `Origin.targets_iff`][equations] identify
  the unique solution and the simultaneous equations in common HOL,
  HOL4 and Isabelle/HOL. [`Origin.portable` and `assignment_iff`][portable]
  work in another model by restricting along a signature map. The
  hypotheses concern the old symbols and local expression meanings.
  The equations determine the fresh symbols. `named` and `later`
  give the canonical lookups and target equations after later declarations.
  Named HOL4 realization requires separated type operations and
  injective constant names.
- The group installs one primitive table. `Reading.describes` and
  `Reading.pinned` justify its actual assignment in the Whole
  history. The ordinary definition list alone does not constrain
  fresh primitives. A termination directive grants no additional
  admission rule.

[`Examples.Client.targets`][client] states all four constructor
equations separately at the final exported symbols, with the actual
imported `Flags.turn`. Changing that import changes two observations.
[`Examples.foldl`][examples] proves that the linked
`Reduce.reduce f xs seed` equals `xs.foldl f seed` for arbitrary
pointed types, steps, inputs and seeds. One client assertion is
deliberately false. Linking preserves it.

## Bounds and reproduction

These are new source clients. They use [pinned Lem][pin] syntax and
do not count as additional upstream library roots. The group shares
one ordered parameter scope and one list element type. Inference solves
one problem for the written clauses, quantifies residual variables in
the first member's order and rechecks every row at the proposed
schemes. It supports fully unsigned groups and partial ground
signatures. With just one of the two polymorphic signatures above,
pinned Lem rejects the later client at the unsigned name. This
adapter declines the group itself. No principal typing result is claimed.

The new rule excludes ambiguous tuple shapes, class dictionaries,
polymorphic recursive instantiation, overlapping patterns, multiple
decreasing columns, escaping peers before the list argument, and
unproved termination. Other [recursion policies](lem-recursion.md)
have their own domains.
For overlapping clauses or a non-list argument, the [supplied clause rule](lem-supplied-clauses.md)
accepts explicit coverage and simultaneous solution proofs.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Spine.Mutual.Tests
PYTHONPATH=tests/lem python3 -B -m recursion.curried
```

The [optional replay][replay] accepts a local Lem repository as its
last argument and builds the pinned OCaml compiler in a temporary
directory. It exports the Lean fixtures, checks both printer selections
and the partial-signature cases, and reports hashes. HOL4 emits a
termination placeholder using `cheat`. Isabelle emits
`lexicographic_order`. The replay does not run either native prover.
The Lean results use neither script.

[adapter]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Adapter.lean
[read]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Read.lean
[source]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Source.lean
[selection]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Selection.lean
[guard]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Thms.lean
[equations]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Equations.lean
[portable]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Portable.lean
[client]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Client.lean
[examples]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Examples.lean
[tests]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Mutual/Tests.lean
[replay]: ../../../tests/lem/recursion/curried.py
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
