# Hiding a label witness in the base calculus

[**Neel Krishnaswami**][notice] wrote *ssa-v2*, including the
[base rules][rules] and the equations in `notes/lab-assertions.md`
§4.11 and `notes/lab-assertions-theory.md` §1.9. The original
Lean revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
The results here are independent Silmaril proofs about that calculus.
The [release guide][release] and [current guide][current] identify the
open direction.

**Unrestricted syntactic hiding remains open.** The new derivations
have the printed conclusion `eqLab L t u B.ex` from the equation
`eqLab L.wk t.wk u.wk B` and its two partial typings. They place
conditions on the entry predicates. The proof of the premise can
use witness-dependent intermediate labels, replacement and loops.
There is no requirement to apply that proof under an arbitrary
argument binder.

## Pick a proof at each entry

Use [`SSA.WitnessElimination.ex_entries`][combined] for a location,
stored value, thread ID or lock witness. The arrows of a nested
label record can use different methods. The stoup, terms and entry
grades are preserved. All three methods work with the standard
five action contracts and effects, even if the proof uses
[additional region equations][tables] such as the
[14 typed heap schemas][heap]. Both partial typings are required at
that interface. The results are about derivability in `Ref.Der`.

| Entry test | How the proof uses it |
| --- | --- |
| [`WitnessViews.exactKey`][key] | With a fixed witness, compatible heaps must agree on the argument. With a fixed argument, they must agree on the witness. Call the wrapped handler on the witness variable itself. The reversible observation restores the original argument. |
| [`WitnessElimination.ex`][finite] | Supply a finite list of pure expressions from the old context. On each component of compatible heaps, one expression must admit a subheap of every input. The expression can differ between components. |
| [`WitnessPackets.Fresh.withTable`][fresh] | Store the argument at one fresh address. At each input the witnesses must supply every potential address except for a set of names carried by one proof-only value. |
| [`WitnessElimination.combined`][combined] | Try the list of expressions first. Check the fresh-address condition only on the components still pending. An empty list uses just the fresh-address proof. |

For specialization, fix the environment **and** argument. Join two
admitted heaps by an edge if both can extend to the same whole.
For each expression mark the components containing an input without
a suitable subheap. Intersect these marked sets over the list.
`remaining_iff` proves that the conclusion on this intersection is
equivalent to the conclusion on all inputs. A discarded component
is covered by one substituted proof, extended by framing. Distinct
components can be separated by the released observable-cover rule.
Dropping individual covered heaps across an edge would need another
argument. `uncovered_iff` does that only under the separate binary
hypothesis. The specialization theorem itself needs only effect
substitution on the standard model and accepts arbitrary witness sorts
and tables.

## Why generate the address first?

Suppose the input is a cell at the argument address `x` containing
a pointer to an unowned address `p`. Witnesses may name any atom
except `x` and `p`. A cell at `p` fits beside this input.
The earlier [packet test][packets] must handle that placement,
although no witness supplies its key.

The new sender takes a proof-only parameter carrying `p`. Thus
`new` must avoid that name. The subsequent inhale of a singleton
cell excludes every already owned address by separation. The
sender contains no parameter lookup. The **region typing** rule
`exReg` removes the parameter. The receiver observes the original
argument and exhales the cell. `newInhaleExhale` and the two beta
rules prove that the composition at the bare stoup is the identity.

The premise is composed with the receiver in the witness context.
For any base witness that supplies the key, the key determines the
witness and conversely. A stored numeral supplies no name.
`exactKey` therefore removes this binder even with the printed
table. For an arbitrary compound witness, `Fresh.ex_arrow` instead
uses the released visible-argument rule at the empty table.
Cancellation recovers the original equation.

The [definitions][freshdefs] keep two requirements separate.

- `Code N A` gives an equivariant injection of the **argument**
  into one heap word. `baseCode` constructs it for every base sort.
  The witness relation can have infinitely many replies.
- `enough_iff` proves exactly when a single parameter sort suffices.
  Every admitted input must have a witness carrying some atom outside
  the support of the environment, argument and entire heap.
  There must also be a **uniform bound** on the number of distinct
  dangling targets outside the environment and argument that no
  admissible witness supplies. The heap itself can grow without bound.
  No enumeration of exceptions needs to be equivariant.

The bound is necessary for this parameter construction. It is not
known to be necessary for derivability. The construction does not
assume a cell address in the environment or a unique witness.

## Keep the region equations

[Table.all_failure_iff][table] works with the standard five
contracts and effects and **any one fixed table of additional
region equations**. Choose `RuleCorrespondence.baseSpecs N` for
the 14 heap rules. The [definitions][tabledefs] require both
partial typings of the premise and conclusion at grade `.none`
at each entry. The equations keep their original grades.

For a fixed context and witness sort, `Table.failure_iff` reduces
failure anywhere in a record to the following single-entry test.

- Use one unrestricted exit `L = .arr C .top .one` and one
  argument sort `A`. Keep arbitrary label terms and arbitrary
  shifted proofs. Use the released minimal-heap basis, with one
  stabilizer orbit of witnesses on each input.
- In `Table.core P es` keep only components missed by every
  expression on the list. Require some heap in the component at
  which two compatible parts can prescribe different arguments
  at a fixed witness, or different witnesses at a fixed argument.
  Also require some heap with a compatible alternative argument
  after hiding. The two heaps can differ.
- The same labels would have to fail on this smaller predicate
  for **every** finite list. `Table.inhabited` forces a live
  component for each list. For a base witness and a one-word
  argument, `Table.fresh_on_core` discharges the goal if the
  outside-name and uniform-bound conditions hold just there.

For the same terms and exits, `Table.core_iff` reflects the
comparison from this reduced predicate to all hidden inputs.
Separate whole components using an observable cover. On the side
without a clash, the witness itself is a reversible key. On the
side without a change of argument, observation of the argument
suffices. This uses neither an unrestricted union rule nor
weakening of the original proof under an argument binder.

To reduce arbitrary records, the proof adapts the released
[exit retraction][single] and [witness basis][basis]. It packs
the exits, projects the entries and changes the exits back with
the known typings of the clients. Rejoining product witnesses
preserves support. For sums, the [released binary equivalence][bit]
accounts for the union. Over all contexts, the exact alternatives
are therefore the binary witness or one of the four base sorts.
The context may change. `Table.of_no_test` gives the positive
direction at a fixed context and witness sort.

With the printed table, [reversible writes to owned cells](borrowed-cell.md)
can make the argument recoverable on the minimal heaps of `Table.core`.
This works with indirect addresses and arbitrary witness sorts. The
one-cell test below defeats this method too.

## Sharper tests at the empty table

Fix any infinite name type with decidable equality. In the original
five-contract calculus with `HeapTypicality.effects` and **no** region
axioms, [`failure_iff`][reduction] proves an equivalence over **all**
contexts and witness sorts. Failure of hiding anywhere is equivalent
to at least one of the following.

1. The released binary test `RecordBasis.ReducedFailure` has an
   instance. This work leaves the binary question separate.
2. `NumberFailure` has an instance. Each admitted input prescribes
   a unique numeral. These numerals are globally unbounded.
3. `NameFailure` has an instance. The witness is one atom repeated
   at the location, thread and lock sorts. A pure projection also
   supplies the pointer-valued case. All witnesses lie inside the
   finite support of their full inputs, or every inhabited input
   admits exactly the complement of that support.

In the last two tests, [`PersistentFailure`][tests] has one entry
and one unrestricted exit. The hidden heaps form an antichain at
each environment and argument. Witnesses form one stabilizer orbit
at each input. Some argument name is absent even after the witness
is supplied. Each input admits a different argument on a compatible
heap, and `WitnessViews.retain` keeps the whole predicate.

Even after deleting the heaps covered by **any finite list** of
pure witness expressions, the conclusion would have to remain
underivable. `active` proves that every such remainder is inhabited.
In the outside-name case, if the argument fits in one word,
`large_exceptions` forces arbitrarily many unsupplied dangling
targets in the remaining components. The environment, argument
and heap may vary with the bound or the list.

No existence of a failure is asserted. The forward proof first
tests the binary disjunct. Only in its absence does it split unions
at individual inputs. For names, the three projections preserve
support on the diagonal, so all 123 original rules admit the
reindexing. Off the diagonal a projection can drop names needed by
replacement. This equivalence does not transfer a hypothetical
empty-table failure to the printed heap table.

The residual proof goal is to derive the equation on the hidden
domain of one of these single-entry comparisons from its arbitrary
shifted proof. In particular a cut can pass through a handler whose
code mentions the witness. [Scoped induction][scoped] cannot simply
erase that handler. Unrestricted pointwise weakening would imply
[the false S2 instance][inline]. Neither obstacle refutes hiding.

## Run a client

```lean
module

public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessElimination.Combined.Thms
public import Silmaril.SSA.WitnessElimination.Reduction.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules

public section
namespace CheckHiding
open SSA SSA.Std Ref RecordSaturation BaseRuleRepair WitnessPackets.Fresh
open HeapTypicality RuleCorrespondence WitnessElimination

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {a b : SBase} {l : sig.LTy} {L : LTyR (model N) Γ l}
  {t u : RTm (model N) Γ l (.lab (.arr (.base a)))}
  {P : Assn (model N) (.base a :: .base b :: Γ)} {φ : Fx}

theorem onPrinted (out : Outside P) (n : ℕ)
    (h : ∀ γ x w, w ∈ (hidden P).sat (γ, x) → (exceptions P γ x w).card ≤ n)
    (e : TypedEquation (baseSpecs N) (effects N) L.wk t.wk u.wk (LTyR.arr (I := model N) (.base a) P φ)) :
    TypedEquation (baseSpecs N) (effects N) L t u (LTyR.arr (I := model N) (.base a) (hidden P) φ) :=
  let ⟨_, ok⟩ := enough_iff.mpr ⟨out, n, h⟩
  withTable (baseSpecs N) (baseCode a) ok e

theorem testsPrinted :
    (∃ Γ Y, Table.Failure (baseSpecs N) Γ Y) ↔
      (∃ Γ, Table.Test (baseSpecs N) Γ RecordObstruction.Bit) ∨
      (∃ Γ b, Table.Test (baseSpecs N) Γ (.base b)) :=
  Table.all_failure_iff (baseSpecs N)

theorem testsEmpty :
    (∃ Γ Y, ExFailure N Γ Y) ↔ (∃ Γ, RecordBasis.ReducedFailure N Γ) ∨
      (∃ Γ, NumberFailure N Γ) ∨ (∃ Γ, NameFailure N Γ) :=
  WitnessElimination.failure_iff

end CheckHiding
```

The [table client][tableclient] uses one domain with all numeral
arguments and all pointer arguments. The numeral part has a
reversible witness, while the pointer part has a clash. No finite
specialization leaves just inputs that supply an outside name.
After reducing to `Table.core`, the fresh-cell proof works.
The same client checks the released [one-cell predicate][loose]
`WitnessViews.Unlinked.loose`. The only owned address is the
witness, and the argument is any different address. Every list
leaves this entire predicate in `Table.core`. No outside name is
available. This is a small test of the unresolved implication,
even with an empty initial value context.

The [finite client][finiteclient] checks a three-code input for
which two witnesses cannot suffice, an unbounded numeral family with
an inhabited core after every finite list, and a failed off-diagonal support comparison.
The [fresh client][freshclient] checks all four witness sorts, an
actual `writeWrite` instance, a label cut that writes the witness,
and exclusion of every old packet and reversible view for the same
input. It also checks a mixed domain where neither fresh names
alone nor any list of pure expressions suffices.

The [limits client][limitsclient] gives an inhabited antichain with
an outside orbit, invisible and ambiguous arguments, and unbounded
dangling targets. Every pure list leaves the entire domain. No
parameter sort works. Two distinct labels still compare there by
product beta. These obstructions concern the methods, and give
no failure of hiding. The client also proves that a pair of
independent names cannot be injected equivariantly into one word.

```sh
lake build --wfail +Silmaril.SSA.WitnessElimination.Combined.Thms \
  +Silmaril.SSA.WitnessElimination.Table.Thms +Silmaril.SSA.WitnessElimination.Reduction.Thms \
  +Silmaril.SSA.WitnessViews.Examples.Thms \
  +Silmaril.SSA.RuleCorrespondence.Derived +Silmaril.SSA.Krishnaswami.Std.Fml.Defs
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/witness-elimination/Finite.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/witness-elimination/Fresh.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/witness-elimination/Limits.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/witness-elimination/Table.lean
lake env leanchecker --fresh Silmaril.SSA.WitnessElimination.Table.Thms
lake env leanchecker --fresh Silmaril.SSA.WitnessElimination.Combined.Thms
lake env leanchecker --fresh Silmaril.SSA.WitnessElimination.Reduction.Thms
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[release]: release.md
[current]: current.md
[tables]: ../../../Silmaril/SSA/HandlerChains/Defs.lean
[heap]: ../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[combined]: ../../../Silmaril/SSA/WitnessElimination/Combined/Thms.lean
[key]: ../../../Silmaril/SSA/WitnessViews/Keyed/Thms.lean
[finite]: ../../../Silmaril/SSA/WitnessElimination/Thms.lean
[fresh]: ../../../Silmaril/SSA/WitnessPackets/Fresh/Thms.lean
[freshdefs]: ../../../Silmaril/SSA/WitnessPackets/Fresh/Defs.lean
[packets]: ../../../Silmaril/SSA/WitnessPackets/README.md
[reduction]: ../../../Silmaril/SSA/WitnessElimination/Reduction/Thms.lean
[tests]: ../../../Silmaril/SSA/WitnessElimination/Reduction/Defs.lean
[scoped]: ../../../Silmaril/SSA/RecordDerivations/README.md
[inline]: comparisons/inline-independence.md
[finiteclient]: ../../../tests/ssa/witness-elimination/Finite.lean
[freshclient]: ../../../tests/ssa/witness-elimination/Fresh.lean
[limitsclient]: ../../../tests/ssa/witness-elimination/Limits.lean
[table]: ../../../Silmaril/SSA/WitnessElimination/Table/Thms.lean
[tabledefs]: ../../../Silmaril/SSA/WitnessElimination/Table/Defs.lean
[single]: ../../../Silmaril/SSA/RecordSaturation/Single/Thms.lean
[basis]: ../../../Silmaril/SSA/RecordBasis/Witness/Thms.lean
[bit]: ../../../Silmaril/SSA/RecordObstruction/Thms.lean
[loose]: ../../../Silmaril/SSA/WitnessViews/Examples/Defs.lean
[tableclient]: ../../../tests/ssa/witness-elimination/Table.lean
