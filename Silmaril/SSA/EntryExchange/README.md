# Base label equations using owned cells

[**Neel Krishnaswami**][notice] wrote *ssa-v2*. These are new Silmaril
proofs about `notes/lab-assertions.md` §§4.1 and 4.11 and
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md` §1.9,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The three sections
on derived rules are unchanged at [the 45-note revision][later].

**Both original label equations are derivable when enough of the caller’s
own cells can temporarily hold the names in the argument.** The test
concerns only the entry predicates. The clients may contain loops, ghosts
and parallel code. In particular the two proofs for meet can use unrelated
replacement and transitivity steps. The unrestricted questions [remain open][open].

## What to check

Use [`SSA.EntryExchange`][api]. All conclusions are finite derivations in
the [123-rule base calculus][der] with the [five standard contracts][specs],
empty region axiom table and `HeapTypicality.effects`. The name type is
infinite with decidable equality. The assertions are equivariant predicates.
Neither theorem requires a separate proof of the endpoint typings.

| Original rule | Premise equations | Sufficient input test at each arrow | Conclusion |
| --- | --- | --- | --- |
| `meet` | `eqLab L t u M`, `eqLab L t u U` | `MeetEntries M U` checks the [core][basis] of the two predicates | `eqLab L t u (M.meet U)` |
| `ex` | `eqLab L.wk t.wk u.wk V` | `ExEntries V` checks the minimal heaps of the hidden predicate | `eqLab L t u V.ex` |

Meet takes the **union** of admitted heaps at an arrow. Hiding takes the
union over all witnesses. Both conclusions keep the prescribed entry
grades and exits. For one ungraded arrow, use `meet_core` or `ex_basis`.

### Counting cells

Choose a finite list of location variables in the original context at
each arrow. For each tested environment γ, argument x and owned heap w,
form the set K of **distinct** addresses of these variables. Require

1. Every address in K is owned in w.
2. Count the names of x absent from γ and from all words in K.
   This count must be at most the number of cells in K whose words
   contain no names outside γ.

This is [`Capacity`][defs]. A pointer to an unknown address can supply
that address in step 2. A number or a pointer into the support of γ
provides one cell of capacity. For example, if the argument contains
`a,b,b` outside γ, a pointer to `a` and a number at two distinct
addresses suffice. The contents and aliases may vary between inputs.

`Capacity.stage` builds the required finite sequence for **any**
standard argument sort. `Capacity.single_iff` simplifies the test for
one cell. If the test holds throughout the union, use
`meet_of_capacity` or `ex_of_capacity` without computing minimal heaps.
For a custom partial bijection, use `Staged.step`. It suffices to end
at a domain where γ supplies the argument’s names or the framed heap
uniquely determines the argument.

## Why the proof can reuse an entire equation

Opening a client at a new argument can make a private name visible and
invalidate a replacement premise. Instead the proof changes the arrow
argument and one owned word together, leaving the original client behind
a stoup let.

- [`Exchange.run`][defs] uses a functional ghost observation of the old
  word and the original write operation. [`send` and `receive`][write]
  type both directions as total, deterministic and nonblocking.
- [`Exchange.restore`][restore] proves the round trip equals the bare
  stoup. Name the old word, normalize on the exact singleton by the
  base replacement rule, frame the rest and hide the word by the
  **region** rule `exEq`. Only this auxiliary code crosses new binders.
- [`Exchange.equation_iff`][change] reflects an equation of the wrapped
  clients by the round trip and typed stoup β. An exchange has the same
  syntax on both sides of a union. In the witness context its graph
  ignores the witness. Its image commutes with both unions.
- The [first pass][room] masks names already in the cells. The second
  stores one outstanding name per usable cell, carrying the old word
  in the new argument. [Masking][mask] follows the sort and preserves
  every alias without ordering the names. The inverse restores the
  complete input **before** entering the client.
- [Reassemble the record][records] by projecting the original equations
  and using product η. No weakening theorem for arbitrary base proofs
  or extra threaded rule is assumed.

## A case beyond branch selection and spare witnesses

In the [worked family][example], the environment names a cell k holding
an arbitrary number. Each input also owns a cell at some b ≠ k holding
n. The address argument x can be any address other than k. The same
heap admits several arguments. Two inputs with different n can have a
common extension by using different private addresses b.

For distinct m and n, `Example.reduced` proves the entire union survives
the core test and `no_selector` excludes an identity-preserving dispatcher.
`combine` derives meet for any two premise proofs. For hiding, the witness
is the stored number n at b and ranges over all natural numbers.
`no_recovery` and `no_packet` exclude argument recovery and every
[covering packet][packets]. `hide` derives the equation from one proof
in the witness context.

**Limit.** In the [empty-context one-cell example][bare] the heap can
be at any address. `Example.empty_limit` proves that no `Staged`
sequence works there. There is no location variable for a first exchange,
and neither stopping test holds. This excludes this method only. It gives
no counterexample to either original equation.

## Reproduce

Save the public client as `Client.lean`.

```lean
import Silmaril.SSA.EntryExchange.Example.Thms

open SSA SSA.Std Ref RecordBasis RecordSaturation
open EntryExchange.Example (Loc Word side family)

variable {l : sig.LTy} {L : LTyR (model ℕ) [Loc] l}
  {t u a b : RTm (model ℕ) [Loc] l (.lab (.arr Loc))}
  {v : RTm (model ℕ) [Word, Loc] l (.lab (.arr Loc))}

-- The two middle labels can differ.
example (p : EqAt L t a (side 0)) (q : EqAt L a u (side 0))
    (r : EqAt L t b (side 1)) (s : EqAt L b u (side 1)) :
    EqAt L t u ((side 0).or (side 1)) :=
  EntryExchange.Example.combine (p.transLab q) (r.transLab s)

-- The middle label can use the witness.
example (p : EqAt L.wk t.wk v family) (q : EqAt L.wk v u.wk family) :
    EqAt L t u (hidden family) :=
  EntryExchange.Example.hide (p.transLab q)

example : core (side 0) (side 1) = (side 0).or (side 1) :=
  core_eq (EntryExchange.Example.reduced Nat.zero_ne_one)

#print axioms EntryExchange.meet
#print axioms EntryExchange.ex
#print axioms EntryExchange.Capacity.stage
#print axioms EntryExchange.Example.no_packet
```

```sh
m=Silmaril.SSA.EntryExchange
lake build --wfail "+$m.Example.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m.Thms +$m.Example.Thms"
lake env leanchecker --fresh "$m.Example.Thms"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[later]: ../../../docs/ssa/ssa-v2/krishnaswami-run-triples.md
[open]: ../../../docs/ssa/ssa-v2/current.md#remaining-proof-questions
[der]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[api]: Thms.lean
[defs]: Defs.lean
[basis]: ../RecordBasis/README.md
[write]: ../../Proofs/SSA/EntryExchange/Write.lean
[restore]: ../../Proofs/SSA/EntryExchange/Restore.lean
[change]: ../../Proofs/SSA/EntryExchange/Change.lean
[room]: ../../Proofs/SSA/EntryExchange/Room.lean
[mask]: ../../Proofs/SSA/EntryExchange/Mask.lean
[records]: ../../Proofs/SSA/EntryExchange/Records.lean
[example]: Example/Thms.lean
[packets]: ../WitnessPackets/README.md
[bare]: ../RecordBasis/Example/Thms.lean
