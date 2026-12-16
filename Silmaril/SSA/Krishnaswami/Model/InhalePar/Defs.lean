module

public import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/InhalePar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Threads that inhale, in a pool (lab-assertions-par.md 6.1, 6.3)

The counterexamples of par 6.1 and par 6.3, in the machine on heaps with ghost steps.

**6.1.**  `Q = k ↦ 0 ∨ (l ↦ 0 ∗ k ↦ 1)` is `havocFam k l`, and `havoc Q` is `exhale Q; inhale Q`.
From `[k ↦ 0, l ↦ 5]`:

* `inhale_before`: after the `exhale`, the `inhale` can add only `[k ↦ 0]`.
* `inhale_after`: after `free l` too, it can add `[k ↦ 0]` or `[l ↦ 0, k ↦ 1]`.
* `seq_exit`: `havoc Q` and then `free l` exits in `[k ↦ 0]` only.
* `pool_exit`: the pool of `free l` and `havoc Q` exits in `[l ↦ 0, k ↦ 1]`.
* `par_seq_fails`: so the pool has an exit that the sequence does not have.  The conclusion of
  `pExits_iff_seq` fails for a thread that inhales.

**6.3.**  `test(Q)` is `inhale Q; exhale Q`.  With `l ≠ m`,

```
c1   =  test(m ↦ 0); test(l ↦ 0)
c1'  =  test(l ↦ 0 ∗ m ↦ 0)
c2   =  inhale (m ↦ 0); exhale (l ↦ 0)
```

* `exits_c1`, `exits_c1'`: each exits, with the state as it was, exactly from the states in which
  `l` and `m` are free.  `c1_out`, `c1_agree`: so they have the same `out` from every state, and
  `c1 ≈ c1'` on `emp`.
* `pool_c1_c2`: from `[l ↦ 0] · u` the pool of `c1` and `c2` exits in `[m ↦ 0] · u`.
* `pool_c1'_c2`: the pool of `c1'` and `c2` has no exit.
* `seq_no_exit_first`, `seq_no_exit_second`: in each order, neither sequence has an exit.
* `par_not_congr`: the three facts together.
-/

@[expose] public section

namespace SSA.InhalePar

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## 6.1: the assertion and the threads -/

/-- `[k ↦ 0, l ↦ 5]` -/
def hStart (k l : 𝔸) : Heap 𝔸 := (single k (Val.num 0)).set l (Val.num 5)

/-- `[l ↦ 0, k ↦ 1]` -/
def hTwo (k l : 𝔸) : Heap 𝔸 := (single k (Val.num 1)).set l (Val.num 0)

/-- `free l` -/
noncomputable def freeT (l : 𝔸) : Tree (GS 𝔸).R Unit :=
  Tree.node (freeA l) fun _ => Tree.ret ()

/-! ## 6.3: `test(Q)` -/

/-- `test(Q); c`, where `test(Q) = inhale Q; exhale Q`. -/
noncomputable def testT (𝓟 : Fam 𝔸 Unit (Heap 𝔸)) (c : Tree (GS 𝔸).R Unit) :
    Tree (GS 𝔸).R Unit :=
  Tree.node (inhA 𝓟) fun _ => Tree.node (exhA 𝓟) fun _ => c

/-- `[l ↦ 0, m ↦ 0]` -/
def hLM (l m : 𝔸) : Heap 𝔸 := (single l (Val.num 0)).set m (Val.num 0)

/-! ## 6.3: the threads -/

/-- `c₁ = test(m ↦ 0); test(l ↦ 0)` -/
noncomputable def c1 (l m : 𝔸) : Tree (GS 𝔸).R Unit :=
  testT (ptFam m 0) (testT (ptFam l 0) (Tree.ret ()))

/-- `c₂ = inhale (m ↦ 0); exhale (l ↦ 0)` -/
noncomputable def c2 (l m : 𝔸) : Tree (GS 𝔸).R Unit :=
  Tree.node (inhA (ptFam m 0)) fun _ => Tree.node (exhA (ptFam l 0)) fun _ => Tree.ret ()

end SSA.InhalePar
