# Neel Krishnaswami’s SSA calculus at 418a92e

**Neel Krishnaswami** wrote the definitions and proofs in *ssa-v2* at
`418a92e2115fbe42c3517ba368f32d789c8cb00f` (16 December 2026).
Silmaril publishes this adaptation with his permission.
The [notice](../../NOTICES/KrishnaswamiSSA/README.md) and
[original guide](ssa-krishnaswami.md) cover attribution, references and
the unchanged pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
The later `lean/` tree is `105c30b090a2698239c719d777f15ca69ae38ffb`.

## Release-acquire histories

These topics correspond to `lean/SSA/RA/<topic>.lean` and
`notes/concurrent/ra/model.md`. Start with the
[memory header](../../Silmaril/SSA/KrishnaswamiDec16/RA/Mem/Thms.lean).
The declarations live in `SSA`.

| Topic | Interpretation | Public API |
| --- | --- | --- |
| View | Pointwise order and join on finite timestamp maps | `RA.View.sup_le`, `RA.View.supp_subset_of_le` |
| Hist | A finite, nonempty history with positive timestamps. Permutations preserve the endpoints. | `RAV.Hist.firstTs_le_lastTs`, `RAV.Hist.lastTs_smul` |
| Mem | Erasure keeps each location’s last value. A split of the resulting heap lifts uniquely to a split of the given history memory. | `RAV.erase_ofHeap`, `RAV.erase_join`, `RAV.erase_split`, `RAV.erase_split_unique` |
| Can | Decompose an enabled scheduler step into the acting slot and its frame. | `Pool.can_fork_parts`, `Pool.can_release_parts` |

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Thms

open SSA

example (h : RAV.Hist ℤ) : 0 < h.lastTs := h.lastTs_pos
example (h : Heap ℤ) : RAV.erase (RAV.ofHeap h) = h := RAV.erase_ofHeap h
```
