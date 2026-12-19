# Hiding a label witness using indirect heap storage

[**Neel Krishnaswami**][notice] wrote *ssa-v2*, including the λ_lab
base calculus, the heap contracts and the claim in Base §4.11 and
theory §1.9 that a witness absent from both labels and their stoup
can be hidden in the entry record. The [released rules][rules] use
the original Lean revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The [release ledger][ledger] and [witness guide][earlier] describe
the earlier results and the open question.

**Unrestricted hiding remains open.** The conditional derivation,
the obstruction to this method and the clients below are independent
Silmaril work developed with OpenAI Codex. They build on the
Silmaril contributors’ typed heap equations, argument recovery,
reversible exchanges and reductions for witness elimination.

The idea is to store the **argument** temporarily in cells the caller
already owns. Other owned data can identify their addresses and the
words to restore. The labels see the original argument and heap.

## Judgment and hypotheses

Fix an infinite type of names with decidable equality. Use standard
`HeapTypicality.effects` and [`RuleCorrespondence.baseSpecs`][heap].
The latter keeps Krishnaswami’s five action contracts and instantiates
the otherwise empty region-equation field of `Std.specs` with the
fourteen typed heap schemas. The proof uses `writeWrite` and
`writeSame` from this table.

[`TypedEquation`][typed] includes both partial label typings at
entry grades `.none` and the equation at the specified grades.
The existing existential rules cover label typing and region equality.
The implication below concerns **label equality**.

Given `TypedEquation … L.wk t.wk u.wk B`,
[`BorrowedCell.ex_of_cores`][api] gives
`TypedEquation … L t u B.ex` under `CoreEntries B`. At each arrow
choose a finite list of pure witness expressions, possibly empty.
On the minimal heaps of [the remaining components][core], one
fixed finite sequence of reversible writes must make the argument
recoverable. A sequence may be empty. Each edit is fixed across
inputs, but the address and words it selects can vary. The list
and the sequence may differ by arrow.
The record can contain products and top. There is no test on the
witness sort, the exits, the client code or the rules used in the
premise derivation.

The simpler `ex_entries` tests all inputs after hiding.
`on_core` is the single-arrow version of `ex_of_cores`. These are
syntactic derivations in `Ref.Der`. They keep the two label terms,
the stoup and every equation grade. They do not assert total
correctness or separate typing derivations at the original grades.

## How much storage suffices?

In the [input tests][defs], `Reads R` requires that, at a fixed
environment, any two replies on fragments of the same heap agree.
Uniqueness at each exact heap alone is insufficient. Coverage is
a separate requirement.

* `of_guide` borrows one cell. Its remainder must tell us the address
  and the word currently there. Use the existing one-word `Code` for
  the argument. Each base sort has such a code.
* `of_columns` uses a jointly injective vector of equivariant words.
  Each input has a common subheap on which the guides identify the
  addresses and old words. The addresses must be distinct, outside
  that subheap and owned by the input. Additional cells are allowed.
* `of_width` constructs the encoding for every standard sort. Unit
  and the empty sort use zero words. Base sorts use one. A product
  uses the sum of the widths. A sum uses one numeric tag and the
  larger width. This is a sufficient size, with no minimality claim.
* `Encodable.step` also permits more general edits. For each input a
  functional forward observation selects a write. A functional
  reverse observation on the result selects the same key and the
  original word. Both observations may use the argument. Each step
  must cover the entire current domain. The final domain determines
  the argument on compatible fragments.

## Why the equation follows

At the bare stoup, [record the two operands][round] using three
proof-only binders for the key and the old and new words. Apply
`observeLaw` and the beta rules. Use `writeWrite` to discard the
first store, then `writeSame` to eliminate the second. Each side
is independently typed. Three applications of the **region** rule
`exEq` discharge the binders. This proves an identity of adapters on
the original input without cancelling an arbitrary frame.

In the [label proof][transfer], compose the supplied equation with
the restoring adapter under the original witness. Hiding the
transported predicate commutes with taking the image of the edit.
Induct on the edits. At the last step apply
`BaseRecordEquality.ex_recoverable` with standard effect substitution.
Cancel the adapters by their derived identity. The receiver restores
the original heap **before** entering either client. No client proof
is weakened under an arbitrary argument, location or word binder.
Framing extends the result from minimal inputs. The released
`core_iff` and record projection rules finish the proof.

## Distinguishing tests

The [indirect client][linked] uses a single thread-ID parameter
whose atom is 0. The input contains `0 ↦ ptr 1` and `1 ↦ 0`. The
witness is 1. The argument can be 2 or any other address except
0 and 1. The unchanged root cell identifies the borrowed address
and the input predicate fixes its initial word. The abstract
observation uses the underlying atom of a thread ID. This adds no
pure conversion or thread action.

The domain is inhabited and minimal with one witness orbit per
input. Every pure list leaves the whole hidden domain in `Table.core`.
No input supplies an outside witness name. Neither the released entry
test, an exposed reversible view, a covering packet nor
[`EntryExchange.Staged`][exchange] applies. The last test has no
location variable for a first exchange. The earlier exchange theorem
works at the empty equation table and can change the argument sort.
Here the argument stays fixed. The new proof uses the printed heap
table. A concrete label cut passes through a handler that writes at
the free witness address. The endpoints are different syntax and the
derived conclusion has an arbitrary equation grade.

The [two-word client][pair] permits both private witnesses 2 and 3
on the same heap and takes two arbitrary addresses as its argument.
Neither direction of the witness graph is functional. The pair of
addresses has no equivariant injection into one word, as in the
[released limits test][limits]. Two columns suffice.

## What remains open

`no_ambient` proves a necessary condition for `Encodable`.
If an admitted heap owns no key in the environment's support, every
name of the argument must already be in that support. Edits preserve
the set of owned keys. At the end, a disjoint permuted copy would
contradict argument recovery.

In the released [`Unlinked.loose`][loose], the environment is empty,
the heap is `y ↦ 0` and the argument is any `x ≠ y`. Even the first
write cannot select its operand. With argument 0, the singletons at
1 and 2 extend to a common heap and require different keys.
For **each** finite list, `loose_core` rules out encoding its
minimal remainder. On this same hidden domain, `loose_projection`
derives equality of `.fst (.pair .stoup .top)` and `.stoup`.

The [fresh-address construction][fresh] remains useful when the
witnesses supply enough outside names. The owned witness in
`loose` supplies none. Generating a fresh address alone gives no
proof of the arbitrary shifted equation in a context that contains
this extra address. Neither obstacle is a countermodel to hiding.
The open task includes proving or refuting the original typed
implication for arbitrary clients even on this one-cell input.

## Run a client

Import the opt-in header. This example has arbitrary argument and
witness sorts, an arbitrary exit record and the supplied equation grade.

```lean
module
public import Silmaril.SSA.BorrowedCell.Thms

public section
namespace BorrowExample
open SSA SSA.Std Ref BorrowedCell BaseRuleRepair RuleCorrespondence HeapTypicality
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {A Y : sig.Ty} {l : sig.LTy} {L : LTyR (model N) Γ l}
  {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}

theorem hideWithStorage (es : List (Tm sig .pure Γ Y))
    (R : Fin (width A) → Assn (model N) (Operand :: Γ))
    (f : ∀ i, WitnessViews.Reads (R i))
    (h : Available R (RecordBasis.basis (WitnessElimination.Table.core P es)))
    (d : TypedEquation (baseSpecs N) (effects N) L.wk t.wk u.wk
      (LTyR.arr (I := model N) A P φ)) :
    TypedEquation (baseSpecs N) (effects N) L t u
      (LTyR.arr (I := model N) A (RecordSaturation.hidden P) φ) :=
  on_core es (of_width R f h) d

end BorrowExample
```

For a disposable checkout with the sources in place and dependencies
prepared, these targets cover the header and the test imports.

```sh
lake build --wfail +Silmaril.SSA.BorrowedCell.Thms \
  +Silmaril.SSA.WitnessViews.Examples.Defs +Silmaril.SSA.WitnessPackets.Names.Thms \
  +Silmaril.SSA.Krishnaswami.Std.Fml.Defs
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/borrowed-cell/CheckLinked.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/borrowed-cell/CheckPair.lean
lake env leanchecker --fresh Silmaril.SSA.BorrowedCell.Thms
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[ledger]: release.md#base-19-record-equations
[earlier]: witness-elimination.md
[heap]: ../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[typed]: ../../../Silmaril/SSA/BaseRuleRepair/Records/Defs.lean
[api]: ../../../Silmaril/SSA/BorrowedCell/Thms.lean
[defs]: ../../../Silmaril/SSA/BorrowedCell/Defs.lean
[core]: ../../../Silmaril/SSA/WitnessElimination/Table/Defs.lean
[round]: ../../../Silmaril/Proofs/SSA/BorrowedCell/Restore.lean
[transfer]: ../../../Silmaril/Proofs/SSA/BorrowedCell/Hiding.lean
[linked]: ../../../tests/ssa/borrowed-cell/CheckLinked.lean
[exchange]: ../../../Silmaril/SSA/EntryExchange/README.md
[pair]: ../../../tests/ssa/borrowed-cell/CheckPair.lean
[limits]: ../../../tests/ssa/witness-elimination/Limits.lean
[loose]: ../../../Silmaril/SSA/WitnessViews/Examples/Defs.lean
[fresh]: ../../../Silmaril/SSA/WitnessPackets/Fresh/Thms.lean
