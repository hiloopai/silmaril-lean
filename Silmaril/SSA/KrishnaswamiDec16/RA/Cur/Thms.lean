module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Cur

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cur.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Currency is equivariant. -/
theorem Cur.smul {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) (π : FinPerm 𝔸) :
    Cur (π • V) (π • p) :=
  Cur.proof_smul h π

omit [Infinite 𝔸] in
/-- Currency for the memory without a location. -/
theorem Cur.remove {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) (l : 𝔸) :
    Cur V (FMap.erase p l) :=
  Cur.proof_remove h l

omit [Infinite 𝔸] in
/-- The view of a new entry is current for the memory with the entry. -/
theorem Cur.wr {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) {l : 𝔸} {t : ℕ} (hV : V.ts l ≤ t)
    (ht : 0 < t) (v : Val 𝔸) : Cur (V.set l t) (wr p l t ht v V) :=
  Cur.proof_wr h hV ht v

omit [Infinite 𝔸] in
theorem vofHeap_ts (h : Heap 𝔸) (a : 𝔸) : (vofHeap h).ts a = if a ∈ h.dom then 1 else 0 :=
  proof_vofHeap_ts h a

/-- The names of the view of a heap are locations of the heap. -/
theorem supp_vofHeap_subset (h : Heap 𝔸) : supp (𝔸 := 𝔸) (vofHeap h) ⊆ supp h :=
  proof_supp_vofHeap_subset h

omit [Infinite 𝔸] in
/-- The view of a heap is current for the memory of the heap. -/
theorem cur_ofHeap (h : Heap 𝔸) : Cur (vofHeap h) (ofHeap h) :=
  proof_cur_ofHeap h

/-! ## The standard steps, and histories from the erasure -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A location of a memory has a history. -/
theorem exists_hist {m : Mem 𝔸} {l : 𝔸} (hl : l ∈ m.dom) : ∃ h, m.val l = some ⟨h⟩ :=
  proof_exists_hist hl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A value of the erasure is the value of the last entry of a history. -/
theorem exists_hist_of_erase {m : Mem 𝔸} {l : 𝔸} {v : Val 𝔸} (e : (erase m).val l = some v) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.lastVal = v :=
  proof_exists_hist_of_erase e

theorem std_read {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ w =
      some ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) :=
  proof_std_read e

theorem std_write {w : Heap 𝔸} {l : 𝔸} (hl : l ∈ w.dom) (v : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w =
      some ({Res.mk ∅ (PUnit.unit, w.set l v)} : Set (Res 𝔸 (PUnit × Heap 𝔸))) :=
  proof_std_write hl v

theorem std_free {w : Heap 𝔸} {l : 𝔸} (hl : l ∈ w.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ w =
      some ({Res.mk ∅ (PUnit.unit, w.erase l)} : Set (Res 𝔸 (PUnit × Heap 𝔸))) :=
  proof_std_free hl

/-! ## (RA-A′): with no hypothesis -/

/-- (RA-A) (0): where the standard action faults from the erasure, the action at a view faults. -/
theorem act_fault (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase m) = none → (mach 𝔸).step ⟨k, (a, V)⟩ m = none :=
  proof_act_fault k a V m

/-- A step of the action at a view erases to a step of the standard action, with the same
result and the same new names; and the view does not go back. -/
theorem act_erase (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' →
        (Std.machD16 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase m') ∧ V ≤ V' :=
  proof_act_erase k a V m

/-- If the action at a view does not fault, a step of the standard action from the erasure,
whose new names are new to the argument, the view and the memory, is the erasure of a step at the
view, with the same result and the same new names. -/
theorem act_lift (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none →
      ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (h' : Heap 𝔸),
        (Std.machD16 𝔸).ActStep ⟨k, a⟩ (erase m) B b h' → Disjoint B (supp a) → Disjoint B (supp V) →
          Disjoint B (supp m) →
            ∃ V' m', (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' ∧ erase m' = h' :=
  proof_act_lift k a V m

/-! ## The data race -/

/-- A `read` of a location whose last entry the view has not seen faults. -/
theorem race_read {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.lastTs) : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none :=
  proof_race_read e hV

/-- A `write` to a location whose first entry the view has not seen faults. -/
theorem race_write {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : V.ts l < h.firstTs) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = none :=
  step_write_race e hV

/-- A `free` of a location whose first entry the view has not seen faults. -/
theorem race_free {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.firstTs) : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = none :=
  step_free_race e hV

/-- The fault that the standard machine has not: the memory with the one entry `(1, v, [l ↦ 1])` at
`l`, and the view `0`.  The `read` at the view faults, and the standard `read` from the erasure
does not. -/
theorem race_example (l : 𝔸) (v : Val 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, RA.View.zero)⟩ (ofHeap (Heap.single l v)) = none ∧
      (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase (ofHeap (Heap.single l v))) ≠ none :=
  proof_race_example l v

/-! ## (RA-A): at a current view -/

/-- (RA-A) (1): at a view that is current for `p`, an action whose standard action does not fault
from `erase p` does not fault from `p · g`. -/
theorem act_safe (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hc : Cur V p) (hj : Join p g m) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none → (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none :=
  proof_act_safe k a hc hj

/-- (RA-A) (2): at a view that is current for `p`, where the standard action does not fault from
`erase p`, a step from `p · g` leaves `g`, and the new view is current for the new part.  The names
of the new view are names of the argument, of the view or of the result; those of the new part may
also be names of the part. -/
theorem act_cur (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hc : Cur V p) (hj : Join p g m) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none →
      ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' →
          ∃ p', Join p' g m' ∧ Cur V' p' ∧
            supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
            supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b :=
  proof_act_cur k a hc hj

/-- (RA-A) (4): a `read` at a view that is current for the part with the location returns the
view, and changes nothing. -/
theorem read_cur {V : RA.View 𝔸} {p g m : Mem 𝔸} (hc : Cur V p) (hj : Join p g m) {l : 𝔸}
    {h : Hist 𝔸} (e : p.val l = some ⟨h⟩) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m =
      some ({Res.mk ∅ ((h.lastVal, V), m)} : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) := by
  rw [step_read (FMap.excl_join_val_left hj e) (hc l h e).2, RA.View.sup_eq_left (hc l h e).1]

/-- Without `vw(e) ≤ V` a `read` may return a later view: the memory with the one entry
`(1, v, [l ↦ 1, l' ↦ 7])` at `l`, and the view `[l ↦ 1]`.  The `read` does not race, and it returns a view
that is not `[l ↦ 1]`. -/
theorem read_view_example {l l' : 𝔸} (hne : l' ≠ l) (v : Val 𝔸) :
    ∃ V' : RA.View 𝔸, V' ≠ (RA.View.zero : RA.View 𝔸).set l 1 ∧
      (mach 𝔸).step ⟨SEOpD16.read, (l, (RA.View.zero : RA.View 𝔸).set l 1)⟩
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) =
        some ({Res.mk ∅ ((v, V'), FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩)} :
          Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) :=
  proof_read_view_example hne v

end RAV

end SSA
