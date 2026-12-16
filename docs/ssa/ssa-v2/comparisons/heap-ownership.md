# When the standard heap needs ownership

**Neel Krishnaswami, *ssa-v2***, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/concurrent/theorems.md` A5
and `notes/concurrent/equations.md` §§4.7–4.8.
See the [source notice](../../../../../NOTICES/KrishnaswamiSSA/README.md).
Krishnaswami proved the guarded laws and described the three failures below.
The counterexample proofs, converse implications and whole-heap comparisons
are new Silmaril results.

All three [ownership tests](../release.md#ownership-tests-in-the-standard-heap)
hold as stated at the level of **process observations**. The
[public header](../../../../../Silmaril/SSA/HeapOwnership/Thms.lean)
uses namespace `SSA.HeapOwnership`. The [trees](../../../../../Silmaril/SSA/HeapOwnership/Defs.lean)
use the original standard thread machine `(SSA.Std.model A).Mt` for an infinite
type of names `A : Type` with decidable equality. The
[client](../../../../../Silmaril/SSA/HeapOwnership/Tests.lean) uses ℕ with
known names `{0, 1}`. Numerals stored in cells are `Val.num`.

## Which direction fails?

`RefNom n c d h` requires `d` to match every observation of `c` at part
`h`. Each row gives an observation of the first program that the second
cannot match. By `Machine.agreeNom_iff` this also rules out `AgreeNom`.

| Source under `lean/SSA/` | First program versus second | Observable difference and public theorems |
| --- | --- | --- |
| [Std/HeapAlong.lean](../../../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Defs.lean#L36-L41) | Write 1 versus write 0 then 1 at key 0. The part is empty. | The stationary frame holds `0 ↦ 1`. Only the single write exits with `Res.mk ∅ (PUnit.unit, emp)`. See `write_exit`, `write_not_refNom`. |
| [Par/GhostAlongComm.lean](../../../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongComm/Defs.lean#L33-L40) | Exhale Q then P versus P then Q. Here P is `1 ↦ 0`, Q is `0 ↦ 0`, and the part is Q. | Only Q first can cover the state with frame Q. Both trees put P's reply first in the result pair. See `exhales_cover`, `exhales_not_refNom`. |
| [Par/GhostAlongHavoc.lean](../../../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongHavoc/Thms.lean#L22-L26) | Exhale `0 ↦ –` versus havoc `0 ↦ 1` then exhale `0 ↦ –`. The part is `0 ↦ 0`. | Only the bare exhale can cover the state with frame `0 ↦ 0`. Both continuations return the same fixed value. See `havoc_cover`, `havoc_not_refNom`. |

For the [write proof](../../../../../Silmaril/Proofs/SSA/HeapOwnership/Write.lean),
`Std.write_stay` forces the unowned write to leave the part intact. A step
must preserve the frame, so it cannot change the stored value. The precise
negative statement excludes every exit. There is always a reflexive `ARuns`.

For the [ghost proofs](../../../../../Silmaril/Proofs/SSA/HeapOwnership/Release.lean),
`takeFrame g` has one move, from the empty frame to `g`, binding no names.
The target clashes with the part until the cell is released.
`Machine.exhale_step_part` requires that the part contain the exact cell
before such an exhale can step. A finite cover can stop before the next action.
The observers are named over `n ∪ supp g`, so the three refutations hold for
every initial name bound `n`.

## Exactly when the guarded laws apply

Each `_agreeNom_iff` uses the original support bounds. Its forward direction
is new. The reverse direction applies Krishnaswami's corresponding law.

- `write_agreeNom_iff` uses `Std.agreeNom_write_write`. For distinct values,
  agreement is equivalent to membership of the key in the part's domain.
  The part and the last value must be supported by `n`.
- `exhales_agreeNom_iff` uses `Machine.agreeNom_exhale_exhale`. For distinct
  keys **with Q already owned**, agreement is equivalent to
  `P ∗ (Q ∗ ⊤)`. Both families and the part must be supported by `n`.
- `havoc_agreeNom_iff` uses `Machine.agreeNom_havoc_exhale`. **With the key
  already owned**, agreement is equivalent to ownership of the exact
  contents required by havoc. `exact_owned_iff` identifies this separating
  precondition with a lookup. Both families, the part and the constant
  result must be supported by `n`.

`ptF_determinate`, `Std.ptAnyF_determinate` and `ptF_entails_any` discharge
determinacy and the strong-to-weak implication. The standard model supplies
equivariance, no invention of names, W1 and W2 where required.

## Whole heaps and pools

[Whole-heap proofs](../../../../../Silmaril/Proofs/SSA/HeapOwnership/Whole.lean)
use `Machine.out`, which records faults, divergence and outcomes.
`write_agree` and `exhales_agree` give `Machine.Agree` on `Set.univ`.
In the exchange test both orders fault on the initial whole heap
(`exhales_out`). In the havoc test they already differ there.
`havoc_out` gives a fault for strong havoc and the exact residual heap
and reply for the weak exhale.

The process comparisons observe exits and covers without fault masking.
They make no assertion about **typed pool equality** or derivability.
In particular they leave the [laws on valid inputs](parallel.md) intact.

## Reproduce

```lean
module
import Silmaril.SSA.HeapOwnership.Thms

open SSA SSA.Std SSA.SepAlg SSA.HeapOwnership

example (n : Finset ℕ) :
    ¬ (model ℕ).Mt.RefNom n (writeT 0 (.num 1)) (writes 0 (.num 0) (.num 1)) emp :=
  write_not_refNom (Finset.notMem_empty 0) (by decide) n

example (n : Finset ℕ) :
    ¬ (model ℕ).Mt.RefNom n (exhalesRev 1 (.num 0) 0 (.num 0))
      (exhales 1 (.num 0) 0 (.num 0)) (Heap.single 0 (.num 0)) :=
  exhales_not_refNom (by simp [Heap.single_val]) (by simp [Heap.single_val]) n

example (n : Finset ℕ) :
    ¬ (model ℕ).Mt.RefNom n (weakExhale 0 PUnit.unit) (havocExhale 0 (.num 1) PUnit.unit)
      (Heap.single 0 (.num 0)) :=
  havoc_not_refNom (w := .num 0) (by simp [Heap.single_val]) (by decide) PUnit.unit n
```

```sh
make check CHECK_TARGETS="+Silmaril.SSA.HeapOwnership.Thms +Silmaril.SSA.HeapOwnership.Tests"
lake env leanchecker --fresh Silmaril.SSA.HeapOwnership.Tests
```
