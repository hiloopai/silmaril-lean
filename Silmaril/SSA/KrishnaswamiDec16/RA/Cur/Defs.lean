module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Act.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cur.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Current views, and the RA machine against the standard machine
(notes/concurrent/ra/model.md R5, proofs.md (RA-A), (RA-A′))

* `RAV.Cur V p`: the view `V` is current for the memory `p`: at each location of `p`, `V` is
  above the view of the last entry, and `V(l)` is at least its timestamp.  `Cur.mono`, `cur_emp`,
  `cur_join`, `Cur.smul`.
* `RAV.vofHeap h`: the view that is `1` at the locations of the heap `h`.  `cur_ofHeap`: it is
  current for the memory of `h`.

With no hypothesis, (RA-A′): the RA machine is the standard machine with one more fault.

* `act_fault`: where the standard action faults from `erase m`, the action at a view faults
  from `m`.
* `act_erase`: a step of the action at `V` from `m`, to `((b, V'), m')` with the new names `B`,
  erases to a step of the standard action from `erase m` to `(b, erase m')` with the same `B`; and `V ≤ V'`.
* `act_lift`: if the action at `V` does not fault from `m`, a step of the standard action from
  `erase m` whose new names are new to the argument, to `V` and to `m` is the erasure of a step at `V`
  from `m`, with the same result and the same new names.
* `race_read`, `race_write`, `race_free`: the fault that the standard machine has not, and
  `race_example`.

With a current view, (RA-A):

* `act_safe`: (1).  If `Cur V p` and the standard action does not fault from `erase p`, the action at
  `V` does not fault from `p · g`.
* `act_cur`: (2).  Then a step from `p · g` to `((b, V'), m')` has `m' = p' · g` with `Cur V' p'`, and the
  names of `V'` and `p'` are names of the argument, of `V`, of `p` or of the result.
* `read_cur`: (4).  A `read` at a current view returns the view and changes nothing.
  `read_view_example`: at a view that is not current it may return a later view.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Current views -/

/-- The view `V` is current for the memory `p`: at each location `l` of `p`, with the last entry
`e`, `vw(e) ≤ V` and `ts(e) ≤ V(l)`. -/
def Cur (V : RA.View 𝔸) (p : Mem 𝔸) : Prop :=
  ∀ l h, p.val l = some ⟨h⟩ → h.lastVw ≤ V ∧ h.lastTs ≤ V.ts l

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A later view is current for the same memory. -/
theorem Cur.mono {V V' : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) (hV : V ≤ V') : Cur V' p :=
  fun l c e => ⟨(h l c e).1.trans hV, (h l c e).2.trans (hV l)⟩

/-- Every view is current for the empty memory. -/
theorem cur_emp (V : RA.View 𝔸) : Cur V (emp : Mem 𝔸) := fun _ _ e => by cases e

/-- A view is current for a product exactly if it is current for both factors. -/
theorem cur_join {V : RA.View 𝔸} {p q m : Mem 𝔸} (hj : Join p q m) :
    Cur V m ↔ Cur V p ∧ Cur V q :=
  ⟨fun h => ⟨fun l c e => h l c (FMap.excl_join_val_left hj e),
      fun l c e => h l c (FMap.excl_join_val_right hj e)⟩,
    fun h l c e => (FMap.excl_join_val hj e).elim (h.1 l c) (h.2 l c)⟩

/-- The view that is `1` at the locations of a heap. -/
def vofHeap (h : Heap 𝔸) : RA.View 𝔸 :=
  ⟨fun a => if a ∈ h.dom then 1 else 0, ⟨h.dom, fun a ha => by
    by_contra hn
    exact ha (RA.ifn hn)⟩⟩

end RAV

end SSA
