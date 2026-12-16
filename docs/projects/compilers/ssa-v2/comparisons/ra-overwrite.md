# Why write-write elimination needs Absorb

**[Neel Krishnaswami][notice]**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §9.5(a–c,g), discusses eliminating the
first of two consecutive release writes and asks how the two orders
compare. These are **new Silmaril proofs** of the law, the necessity
of Absorb and a separation on Krishnaswami's original stores.

**Abstract trace inclusion implies neither concrete trace inclusion nor
exact framed refinement.** Writing `w` refines writing `v` then `w`
to the same location in the abstract model of **Yotam Dvir, Ohad
Kammar and Ori Lahav** ([DKL, ESOP 2024, full version][full], Fig. 3,
§§6.3, 6.6 and Table 1). Both other orders reject this transformation
even if `v = w`.

## The comparison

[`SSA.RARelease.Overwrite.separation`][api] holds for every fixed
location `i : Fin n` and every pair of payloads. It constructs a valid
concrete trace and a compatible pinned part. There is no assumed
inclusion, witness state or message inequality.

| Observation | Checked result |
|---|---|
| DKL compositional abstract denotations | `absorb` matches **every** trace of the single store. The proof [splits][split] its primitive segment at a rational strictly between the larger of its start and the writer's coordinate and its right endpoint. Both new publications are valid. Mumble puts them in one transition. Absorb restores the original interval, final view and payload. `seq_mono` puts the inclusion in sequencing contexts. |
| DKL concrete denotations | `localCount` sums the increase in memory size **inside** each transition, ignoring environment writes between transitions. `rule_count`, `bind_count` and `releases_count` establish preservation, addition and the exact count for a list of stores. `disjoint` excludes even one shared trace for the two programs. |
| DKL without Absorb | `decrease_iff` identifies precisely the Absorb instances on valid traces. Tighten preserves the count and Dilute increases it by one. `necessary` excludes every concrete single-store trace from the two-store denotation with the other nine rules allowed at every point. |
| Pinned nominal outcomes | `common` recovers the entire ordered release list and result from one shared exit. `exact_iff` holds on every [compatible store][packing]. `framed_iff` holds for **any precondition containing at least one such part**, with every joinable frame. The two lists and results have to be identical. No currency assumption or finite-payload premise is needed. |

In particular, the last result also rejects elimination under the
universal pinned precondition. The exact order observes persistent
histories and published views. For a different observation see the
[log order and its append hypothesis][log].

## Which abstract semantics?

The [definitions][defs] use DKL's **compositional** abstract semantics
on primitive assignments with fixed arguments and their sequencing.
`All` combines the seven generating and concrete rules with the three
abstract rules. `redundant` proves that first closing under the seven
rules and then under all ten gives precisely the least closure under
all ten. This lets the proof reuse the existing primitive and bind.
`Without` excludes the explicit Absorb pattern, with its freshness and
dovetail conditions. No other rule on valid traces has that pattern.

The [read-prefix][prefix] and [alternating][sequence] comparisons
use the retroactive presentation of the abstract semantics. DKL
Lemma 7.4 relates the presentations. **The present separation uses
compositional closure directly and does not depend on that lemma.**
The checked law uses constant locations and payloads, unit results
and arbitrary environment interruptions. It makes no claim about
eliminating an effectful argument computation, or about the forward
comparison for arbitrary interrupted programs.

## Public import

Run `lake build --wfail +Silmaril.SSA.RARelease.Overwrite.Examples`
and `lake env lean -DwarningAsError=true Client.lean` on this client.
[Another client][examples] publishes a flag afterward.

```lean
import Silmaril.SSA.RARelease.Overwrite.Examples
open SSA SSA.RARelease SSA.RARelease.Overwrite
#print axioms separation
#print axioms framed_iff
#check Examples.duplicate

example (i : Fin 2) (v w : Bool) :
    Traces.Incl (write i w) (twice i v w) := (separation i v w).1

example (i : Fin 2) (v w : Bool) :
    ¬ (raW ℕ Bool).Refines (emit () [(i, w)]) (emit () [(i, v), (i, w)])
      (RADKL.compatible 2 Bool) := (separation i v w).2.2.2
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[full]: https://www.cs.tau.ac.il/~orilahav/papers/esop24full.pdf
[defs]: ../../../../../Silmaril/SSA/RARelease/Overwrite/Defs.lean
[api]: ../../../../../Silmaril/SSA/RARelease/Overwrite/Thms.lean
[examples]: ../../../../../Silmaril/SSA/RARelease/Overwrite/Examples.lean
[split]: ../../../../../Silmaril/Proofs/SSA/RARelease/Overwrite/Split.lean
[packing]: ../../../../../Silmaril/SSA/RADKL/Bridge/Defs.lean
[log]: ../../../../../Silmaril/SSA/RAMovingFrame/README.md
[prefix]: ra-release.md
[sequence]: ra-sequence.md
