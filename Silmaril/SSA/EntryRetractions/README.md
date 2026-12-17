# Can temporary storage replace a named cell?

[**Neel Krishnaswami**][notice] designed the base assertion calculus in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril impossibility proofs about one way of deriving
the rules in `notes/lab-assertions.md` §4.11 and
`notes/lab-assertions-{theory,proof}.md` §1.9.

**In an empty context, no reversible packing can take an inhabited
[reduced meet domain][basis] to one handled by [cell exchanges][exchange]
or [branch selection][cover].** For hiding, a single admitted argument
carrying a name precludes packing into the cell-exchange test. Fresh
keys, arbitrarily large temporary heaps, different argument sorts,
label products and recursive handlers are all allowed.

The underivable equation is the **round trip at the bare stoup**.
Derivability of the two unrestricted [client equations][ledger] remains
open. The proof neither assumes nor refutes S2.

## What counts as reversible packing?

A sender `s` takes an original input and jumps with a new argument on
a possibly different heap. A receiver `r` accepts the new input and
jumps back. Each is an arbitrary base label term in the original data
context. The test equation is `eqLab K (.slet r s) .stoup M` at the
original entry `M`. It requires restoration of the original argument,
entry index and heap in **every caller frame**. An equation of this
form would let a proof change representations without opening either
client under a new binder.

For meet let `M = L.meet R` and let `U, V` be the two proposed
target records. The sender must land in their union. The same
receiver must take `U` to `L` and `V` to `R`. The two receiver
typings let a proof wrap each premise equation separately. For hiding, the
sender lands in the hidden record `W.ex`. The impossibility proof
needs no separate typing of the receiver. For the negative result the exits of **all**
these typings may be enlarged by framing with true (`star .top`). Modes
and grades are arbitrary.

## Check one environment

Let `G` be the finite set of names in the environment. A footprint
owns no ambient address when its **keys** avoid `G`. Its stored
pointers may refer to `G`. The [input tests][defs] work on records
of any shape.

| Source input at one environment | What every such encoding preserves | Underivable round trip |
| --- | --- | --- |
| `ConflictAt L R γ` | At the same entry and argument, one part belongs to each side and neither part contains any footprint of the other side. The parts fit in one whole with no ambient key. The argument has a name outside `G`. The target again has all these properties. | `no_meet_retraction` if `MeetEntries U V` or `BaseRecordEquality.Covered U V`. |
| `MissingName M γ` | Some admitted part owns no ambient key and its argument has a name outside `G`. Such an input persists in `W.ex`. | `no_ex_retraction` if `ExEntries W`, or if `WitnessPackets.Covered W` and every **admitted** witness at γ has support in `G`. |

The surviving name may differ from the original one. In particular,
returning a fresh key in place of an address cannot make the new
argument visible. [Witness packets][packets] can still work if
witnesses themselves supply extra names.

The [public API][api] uses namespace `SSA.EntryRetractions`.
`conflict_of_reduced` checks every inhabited reduced test at a
name-free environment. `conflict_preserved` and `missing_preserved`
apply repeatedly. `conflict_core` preserves **both** sides through
the joint minimal-heap test, so alternating packing and minimization
does not eliminate the conflict. Only partial semantic typing and the
framed identity are needed for these invariants. The two negative
derivability theorems use [all 123 historical rules][rules],
[the five contracts][specs], the empty region axiom table and
`HeapTypicality.effects` over infinite names with decidable equality.

## Why a fresh key does not finish the proof

1. [Reserve the ambient addresses][factor] in a caller frame of
   numeric cells. This frame fits by the key test. The round trip
   must have a successful run on the resulting whole. Split it at
   the receiver and choose private names away from the initial
   whole and `G`. The sender typing ensures the reserved cells
   are still present at the split.
2. [Replay a particular finite run][frames]. A new frame must fit
   at the endpoints, avoid the keys used in intermediate heaps
   and not mention the private names of the run. No locality,
   typing or nonblocking promise is needed for replay. This covers
   all four ghosts as well as the five real actions.
3. [Cross two runs][cross]. Suppose every name passed to the
   receiver lies in `G`. Fix `G` and move the rest of the
   intermediate heap away from both runs, changing the original
   argument. Replay the sender beside this copy. A permuted
   receiver run starts on the very same enlarged heap and returns
   the changed argument. The assumed identity forbids that result.
4. [Use the same split for every decomposition][factor].
   `factor_frames` removes the reserved cells by heap cancellation.
   If one intermediate part contained a footprint of the wrong
   side, the receiver typing on that same run would force the
   original part to contain one as well. [Both minimal parts
   survive][conflict]. A separate permutation gives compatible
   footprints for two distinct arguments, defeating functional
   recovery. No first exchange can use a location in `G`.

The reservation is only a **test frame**. The argument gives no
base rule for acquiring a cell at a specified address or cancelling
a frame from an arbitrary client equation. A proof using the clients
themselves, or an independent transport of replacement across a fresh
parameter, need not factor through a reversible change of entry.

## One-cell test and reproduction

In the [public client][examples] the context is empty, the argument
is an arbitrary address and each side owns one cell **at any address**
containing 0 or 1, respectively. The cells can coexist. `meet_test`
and `hide_test` quantify over all intermediate records and terms.
The client also checks an identity retraction without the target tests
and a derivable projection equation at the union.

Save this as `Client.lean`.

```lean
import Silmaril.SSA.EntryRetractions.Examples

open SSA SSA.Std Ref EntryRetractions EntryRetractions.Client
open RecordBasis.Example (Loc)

variable {k : sig.LTy} {U V : LTyR (model ℕ) [] k}
  {s : RTm (model ℕ) [] k (.lab (.arr Loc))}
  {r : RTm (model ℕ) [] (.arr Loc) (.lab k)}

-- Even with a valid round trip, the target still has a conflict.
example (pack : TypLab ((U.meet V).star .top) s ((side 0).meet (side 1)))
    (a : TypLab ((side 0).star .top) r U) (b : TypLab ((side 1).star .top) r V)
    (eq : AgreeLab (.slet r s) .stoup ((side 0).meet (side 1))) :
    ConflictAt U V () :=
  conflict_preserved (cells Nat.zero_ne_one) pack a b eq

#print axioms no_meet_retraction
#print axioms no_ex_retraction
```

```sh
m=Silmaril.SSA.EntryRetractions
lake build --wfail "+$m.Examples"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m.Thms +$m.Examples"
lake env leanchecker --fresh "$m.Examples"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[basis]: ../RecordBasis/README.md
[exchange]: ../EntryExchange/README.md
[cover]: ../BaseRecordEquality/README.md
[packets]: ../WitnessPackets/README.md
[ledger]: ../../../docs/ssa/ssa-v2/current.md#remaining-proof-questions
[defs]: Defs.lean
[api]: Thms.lean
[examples]: Examples.lean
[rules]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[factor]: ../../Proofs/SSA/EntryRetractions/Factor.lean
[frames]: ../../Proofs/SSA/EntryRetractions/Frames.lean
[cross]: ../../Proofs/SSA/EntryRetractions/Cross.lean
[conflict]: ../../Proofs/SSA/EntryRetractions/Conflict.lean
