# Comparing RA refinement with closed trace inclusion

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §§9.5(a,b,g), 11.3,
leaves the comparison of the [original RA orders][orders] with closed trace
inclusion open. The following are **new Silmaril proofs** for finite,
sequential programs that branch on acquire reads at fixed locations.

**Exact refinement implies abstract trace inclusion. The converse fails.**
Inclusion is equivalent to the existing [log order][logs] with identity
clocks, tested on *all* compatible states. The specification may finish
with an earlier view. In both orders the implementation is on the left.

## Source and interpretation

**Yotam Dvir, Ohad Kammar and Ori Lahav** (DKL),
[*A Denotational Approach to Release/Acquire Concurrency*][esop],
ESOP 2024. Numbering follows the [full version][full] used in §9.5,
SHA-256 `a3ea49650caf238e48438612a2c2b04ae391085589c7a99dccb7fcb420ca3e12`.
See also their [2025 journal article][toplas].

We take DKL's **retroactive presentation** of the abstract denotation of
closed ground programs (Lemma 7.4). The Lean definition applies the three
abstract rewrites to the completed concrete denotation. The identification
with applying all ten rules at every term former is DKL's published result.
We do not assume it as a Lean axiom or reprove their general commutation
theorem. The proofs below use the specified retroactive denotation directly.

| Source claim or construction | Representation and checked result in `SSA.RADKL` |
|---|---|
| DKL §§4–5, Fig. 5 | [`Code n V X`][defs] has return leaves and exhaustive branches on a read at a `Fin n` location. In the paper take finite storable values `V` and ground results `X`. Branches correspond to case analysis after a read. `Eval` joins the published view without spontaneous forwarding. `ValidMem` requires separated rational intervals, downward message views and only minimal messages on cycles. |
| §§6.1–5, concrete model | Identity transitions can be recorded by their snapshots. `Valid` requires a nonempty growing chronicle with downward delimiter views. `read` starts with equal views pointing at the message. `seq` concatenates at ordered intermediate views. `Close` takes least closure under Loosen, Expel, Condense, Stutter, Mumble, Rewind and Forward. [`denote_load`, `denote_bind`][thms] prove that decision trees preserve these operations. |
| §6.6, Lemma 7.4 | [`Abstract`][adefs] uses general transitions and checks the local message bounds. Tighten, Absorb and Dilute each end with a local message. [`diagonal_iff`, `abstract_iff_concrete`][abstract] prove that abstract closure preserves **and reflects** inclusion in this fragment. |
| Theorems 7.8–9, Lemma 7.10 | `sound` embeds an evaluation as one transition. `Abstract.evaluation` recovers the returned value even when the trace adds local messages. `Refines.bind` and `Refines.adequate` give directional value adequacy in read-only decision-tree contexts. DKL's Theorem 7.9 covers their full typed program contexts. |
| Krishnaswami §§9.1–5 | [`lower_load`, `lower_bind`, `exits_iff`, `safe`][bridge] use the pinned `Tree`, `raW` and nominal exits. [`value_iff_exit`][abstract] matches the values of abstract single-transition traces to actual exits from the represented opening state. |
| §9.5(g), comparison | [`refines_abstract`, `along_abstract`, `abstract_iff_log`][abstract] compare the original fixed and moving orders and the view order respectively. [`refAt_iff`, `refines_iff`, `logRefAt_iff`][bridge] expose the precise final-view tests. |

## Why the comparison works

For a valid concrete trace, [`trace_iff`][thms] postpones the reads to
the *closing* memory, keeping the initial view. Messages persist, and the
environment can add them at any location. Exact execution must return the
specified value with a view bounded above by the trace's final view.
Rewind, Mumble, Forward and Stutter reconstruct such a trace. The converse
also checks the environment rules. In particular, Condense can pull views
before the message it removes first appears.

[`Represents`][packing] uses keys below `n` for whole histories and key
`n` for the reader. Values and results have nominal instances, and
`Finite V` supplies finite support for the branching tree. The clock
preserves and reflects order on each location's occupied endpoints.
`ranks_rank` and `represents_exists` supply a packing for every valid
snapshot and downward view. Gaps are allowed. The clock is fixed during
the pinned run. Recomputing ranks after interference need not preserve
earlier ranks.

[`trace_iff_exit`][bridge] uses this packing at the **closing** snapshot.
The pinned run binds no names, cannot fault or diverge, and leaves every
cell except the reader unchanged. Extra compatible frames are allowed.
After `abstract_iff_concrete`, `Included.ra_bind` allows a common supported
pinned continuation, and `Included.ra_inter` allows a safe peer on a
separate part with a common name bound.

## Checked boundaries

| [Test][boundary] | Consequence |
|---|---|
| `Boundary.abstract_strict`, `separation`, `discard_iff` | An unused read and pure return have equal abstract denotations. On a stale two-message history, introducing the read fails both pinned orders. Before a pure return it preserves exact refinement precisely when the reader is current at the queried location. |
| `Boundary.interruption` | Every frame of an initial part preserves its sole false message. A DKL interruption adds a true message at that very key, which the next read can return. Testing one initial part cannot replace testing all compatible stores. |
| `Boundary.dilute_return` | A correction to §9.5(a)'s summary of Dilute. The split can start from an **environment** message. Even pure return has an abstract trace with a new local same-value message. Abstract and concrete trace **sets** differ. |
| `Boundary.interval_boundary` | Moving the start of the second interval from 0 to 1 preserves endpoint ranks but makes room for a successful CAS after the first message. In the common packed store the successor is occupied. The pinned CAS cannot return true. DKL returns the old value, false on this successful update. |

These results give no translation of arbitrary writes, RMWs, shared
parallel terms, higher-order functions, allocation, faults or divergence.
The CAS example tests the operational success condition of Fig. 5 and
rules out extending this particular packing unchanged. Full abstraction
and the comparison for the entire languages remain open here.

## Public client

Run `lake build --wfail +Silmaril.SSA.RADKL.Examples`, then
`lake env lean -DwarningAsError=true Client.lean` on the following.
The [library client][examples] also selects a third read using both replies.

```lean
import Silmaril.SSA.RADKL.Boundary.Thms
open SSA SSA.RADKL
#print axioms abstract_iff_log
#print axioms value_iff_exit
#check Boundary.abstract_strict
#check Boundary.interval_boundary

example (i : Fin 3) (f : Bool → Bool → Code 3 Bool Bool) :
    Refines (.ask i fun v => f v v) (.ask i fun v => .ask i (f v)) :=
  refines_abstract (reuse_read i f)

example (h : RA.WStore ℕ Bool) (ok : h ∈ compatible 1 Bool) :
    Silmaril.SSA.RAMovingFrame.LogRefAt false (lower Boundary.discard) (lower Boundary.skip) h :=
  abstract_iff_log.mp Boundary.abstract_strict.1 h ok
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ra.md#what-the-orders-compare
[logs]: ../../../../../Silmaril/SSA/RAMovingFrame/README.md
[esop]: https://doi.org/10.1007/978-3-031-57267-8_5
[full]: https://www.cs.tau.ac.il/~orilahav/papers/esop24full.pdf
[toplas]: https://doi.org/10.1145/3715096
[defs]: ../../../../../Silmaril/SSA/RADKL/Defs.lean
[thms]: ../../../../../Silmaril/SSA/RADKL/Thms.lean
[adefs]: ../../../../../Silmaril/SSA/RADKL/Abstract/Defs.lean
[abstract]: ../../../../../Silmaril/SSA/RADKL/Abstract/Thms.lean
[packing]: ../../../../../Silmaril/SSA/RADKL/Bridge/Defs.lean
[bridge]: ../../../../../Silmaril/SSA/RADKL/Bridge/Thms.lean
[boundary]: ../../../../../Silmaril/SSA/RADKL/Boundary/Thms.lean
[examples]: ../../../../../Silmaril/SSA/RADKL/Examples.lean
