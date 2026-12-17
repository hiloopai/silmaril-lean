# Native RA termination from either lower closure

[Neel Krishnaswami][notice] asks in *ssa-v2*, `notes/concurrent/total-runs.md`
§10.8, what a total judgment interpreted through sequential consistency (SC)
guarantees on the non-atomic release–acquire (RA) machine.

**Both proposed closures give the native framed total triple for a closed
region that returns the full obligation.** At every admitted start there
is an actual RA exit. No schedule can fault, diverge or reach a deadlock.
The proof and the two RA interpretations here are independent Silmaril
additions. The author’s threadwise `raTot` and rule tables are unchanged.

## The contract

Import [`Silmaril.SSA.NativeRATotal.Thms`][api]. In
`SSA.NativeRATotal`, apply `closed_below` for T↓ or `closed_cl` for T⇓.
Use any `R : RAV.Over I.Mt Mem` over Krishnaswami’s designated model.

1. Give I0 for the SC base actions. A defined action must have a
   nonempty outcome set. On the standard heap use `not_blocked`.
2. Give validity of the closed region with return assertion
   `(obsA T [Y] ⊤ ∅).star F` in the chosen closure.
3. For **every** SC world `w ∈ Pre`, the entry assertion must admit
   `((w, emp), Obs.obs ⊤ ∅)`. The main starts alone with no handles
   or held levels and can create locks and children.

The conclusion is Krishnaswami’s `RAV.RPoolTripleTotalV R.MR` with
`R.upPre Pre` and `plusR (R.upQ (fun _ => exitPostT F) ∅)`.
For **every** view `V` and history split `Join p g m` with
`R.erase p ∈ Pre` and `R.Cur V p`, run from `m` at `V`. The frame
`g` may be stale. For each exit and finite set of names, the nominal
outcome has a representative whose bound names are disjoint from
that set. It retains `g` and has a main view at least `V`. That view
is current on a returned subpart whose erasure satisfies the post.
There may be residual resources.
No separate SC or RA safety or termination hypothesis is needed.

## Which witnesses and which runs?

The [definitions][defs] use exactly the erasure `eraseL R` and the
currency and name test `(raPart R T).Kn`. The current lift `raSect`
represents every SC holding within the same bound. For either closure
the `_iff` lemmas preserve and reflect validity at a reservation,
for regions at every environment and for labels at every incoming value.

- **T↓** requires run validity and a threadwise total upper tree in
  SC order. The tree and enlarged reservation can depend on the
  holding and initial reservation. One witness serves every allowed
  ceiling and lockset there.
- **T⇓** uses the hereditary SC stages at each allowed ceiling and
  lockset. Replacements can occur within the stages. We use
  `pointwise_hereditary` in one direction only. The argument does
  not extract a single threadwise upper tree from T⇓.

| API | Premises used in the scheduler proof |
| --- | --- |
| `not_diverges` | Equivariant formula semantics, a hereditary main on `(w, emp)` with empty stop post, and a split of the erased memory. Any view, ceiling and lockset. |
| `not_deadlocks` | Also I0, top ceiling, empty entry lockset and empty lockset at every allowed return. No view currency needed for this exclusion. |
| `total`, `total_at` | Add current owned memory for safety and framed exits. At tree level the reservation and hereditary post may vary with the input world. The fixed target post needs no finite support. |
| `exists_exit` | Any native total triple for an `Over` pool gives a concrete `RPoolExitsV` at each admitted split. |

[The proof][schedule] extends the reservation to cover the main name
and both parts of the erased split. A divergent RA run gives a divergent
SC scheduler run. An RA deadlock gives SC blocking. At a still observer
these contradict [hereditary SC progress](hereditary-end.md). Safety and
the post come separately from [closed adequacy on runs](closed-over.md).
To obtain a positive exit, transfer the three exclusions back to SC,
use finite support of the scheduled tree, then lift its exit to RA.
There is no fairness premise or bound on the number of steps.

## Lowering a native guarantee

For `Pool.LeRet M sem D c d (w, emp)` and `R.CurAt V w m`,
`diverges_mono` maps possible divergence of `c` to divergence of `d`.
`deadlocks_mono` does the same for deadlock under I0. Both use the
**same** physical history and view. Thus exclusion transfers downwards.

[`total_of_le`][order] also transfers a native total triple with a
lifted SC post `Q` when, at one reservation per input, the upper tree
is SC run-valid for `Q` and the lower tree is below it. That validity
lets us reconstruct the native framed post. The theorem does not
transfer arbitrary predicates on raw histories or exact view clocks.
The closure theorems above need no separate upper-triple premise.

## Worked example

[The client][client] uses Krishnaswami’s G1 fork and join. The
child annotation allows any value at the supplied address. The
strengthened contract requires the initial zero cell back.
`closures` proves both interpretations hold and threadwise `raTot`
fails at this contract. `total_cell` proves the native total triple.
`framed_exit` gives a real return fresh for any finite set with the
original frame and a current zero cell. `initialized` supplies the
canonical history and view, and excludes all three bad behaviors.

Here is how to use an SC region certificate on the standard RA heap.

```lean
import Silmaril.SSA.NativeRATotal.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

open SSA SSA.Designated SSA.Designated.Ref SSA.Designated.SC.Std SSA.NativeRATotal
open scoped SSA.ProdAlg
local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

example {Y : SSA.Std.sigD16.Ty} {φ : Fx} {P : CAssn (thr ℕ) []}
    {F : CAssn (thr ℕ) [Y]} {r : CTm (thr ℕ) [] .nil (.arr Y) .reg} {Pre : Set (Heap ℕ)}
    (cert : (SSA.Ref.scTotCl (thr ℕ)).ValidReg
      (.arr Y ((SSA.Designated.Ref.obsA (thr ℕ) [Y] ⊤ ∅).star F) φ) r P)
    (entry : ∀ w ∈ Pre, ((w, SepAlg.emp), Obs.obs ⊤ ∅) ∈ P.sat .unit) :
    let R := RAV.overT ℕ
    RAV.RPoolTripleTotalV R.MR (St.init (r.den .unit).forget) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT F) ∅)) :=
  closed_cl _ not_blocked ((hereditary_region_iff _).2 cert) entry
```

```sh
make check CHECK_TARGETS="+Silmaril.SSA.NativeRATotal.Thms +Silmaril.SSA.TotalClosureBounds.Examples.Thms +Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Thms"
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/native-ra-total/Client.lean
lake env leanchecker --fresh Silmaril.SSA.NativeRATotal.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 NativeRATotal
```

## Source boundary

At `aa55df56b101537cecd84b3411535fad12ca07fb`, lines 1386–1394 of
`notes/concurrent/total-runs.md` propose the two comaps and leave native
nondivergence and deadlock exclusion unchecked. The note’s SHA-256 is
`23cd6f2e09373429be5d5afd63f790fc87cfeef56a137a7c789bd74261f9d78d`.
The source interfaces are `lean/SSA/RA/SafetyInst.lean` (lines 54–71),
`lean/SSA/SC/Conc/TotBelow.lean` (47–60), and `lean/SSA/RA/Adequacy.lean`
(163 onward). The [earlier partial interpretation](ra-erased-runs.md)
and [author’s end theorem](../krishnaswami-ra-end-runs.md) retain the
threadwise premise for total mode. This result is semantic. It neither
changes syntactic soundness assumptions nor extends the erasure
argument to the atomic machine or to an active external observer.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/NativeRATotal/Thms.lean
[defs]: ../../../../Silmaril/SSA/NativeRATotal/Defs.lean
[schedule]: ../../../../Silmaril/Proofs/SSA/NativeRATotal/Schedule.lean
[order]: ../../../../Silmaril/Proofs/SSA/NativeRATotal/Transfer.lean
[client]: ../../../../tests/ssa/native-ra-total/Client.lean
