module

public import Silmaril.SSA.RALockTranslation.Pointers.Defs

/-! Repeated acquisition of Neel Krishnaswami's two-cell hidden-pointer lock.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
private theorem pointer_support (x : A) : Supports (↑({x} : Finset A) : Set A) (pointerPost x) := by
  refine supports_set fun π hf p ⟨⟨a, ha, hv⟩, he⟩ => ?_
  refine ⟨⟨π a, ?_, ?_⟩, ?_⟩
  · rw [← hf x (by simp)]
    exact π.toPerm.injective.ne ha
  · change π • p.1 = _
    rw [hv, Val.smul_name]
  · change π • p.2 = _
    rw [he]
    exact NomSepAlg.smul_emp π

/-- The original local lock can lend a name absent from its own support. -/
theorem pointer_source (x : A) :
    (heapThreads A).Triple (heapSection (listFam x) (headRead x)) {Heap.empty} (pointerPost x) := by
  have hs := Tree.supports_op (supp_supports (𝔸 := A) (⟨.read, x⟩ : (heapSig A).Act))
  have hq := pointer_support x
  refine (section_iff (listFam_determinate x) hs hq).mpr ?_
  have ht : Supports (↑({x} ∪ supp (listFam x) : Finset A) : Set A)
      (starPost (pointerPost x) ((listFam x).sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost hq (fun π hf => (listFam x).funSupports π hf ())
  refine LocalAct.triple Heap.w1 (heap_localAct _) ht ?_
  rintro w ⟨h, k, he, ⟨a, ha, rfl⟩, hj⟩
  have ex := Heap.join_val (join_comm hj) (cell2_val x a)
  refine ⟨by rw [SSA.step_read, ex]; exact Option.some_ne_none _, ?_⟩
  intro O B b z ho hm hb _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem ex ho hm hb
  exact ⟨h, cell2 x a, ⟨⟨a, ha, rfl⟩, he⟩, ⟨a, ha, rfl⟩, hj⟩

/-- Both acquisitions work with the moving private key. No inequality
between the two replies may be inferred from the hidden name. -/
theorem pointer_twice (l τ x : A) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (readTwice l τ x) (pre τ {Heap.empty}) (result (pointerPost x)) := by
  have hs := Tree.supports_op (supp_supports (𝔸 := A) (⟨.read, x⟩ : (heapSig A).Act))
  have hq := pointer_support x
  have h (n : A) := translate l n (listFam_determinate x) (c := headRead x) hs hq
    (Acts.op (by intro e; cases e)) (pointer_source x)
  refine sequence (h τ) ?_ (supports_locked (El := One) (i := ()) _ l
    (k := fun _ : Val A => headRead x) (fun π hf _ => hs π hf)) hq
  intro p
  have ht := h p.2
  exact ⟨ht.acts, fun w ⟨k, hk, hw⟩ => ht.triple w ⟨k, hk.2, hw⟩, ht.sup, ht.supQ⟩

/-- The guarded resources can be initialized for each possible hidden pointer. -/
theorem pointer_realizable (l x a : A) (hl : l ≠ x) (ha : l ≠ a) (hx : a ≠ x) :
    ∃ w ∈ (resource l (listFam x)).sat (), w ∈ scA l (cell2 x a).val := by
  obtain ⟨w, hw⟩ := (scA_nonempty_iff l (cell2 x a)).mpr (by
    simp [cell2, Heap.set_val, Heap.single_val, hl, ha])
  exact ⟨w, ⟨cell2 x a, ⟨a, hx, rfl⟩, hw⟩, hw⟩

end SSA.RALockTranslation.Proofs
