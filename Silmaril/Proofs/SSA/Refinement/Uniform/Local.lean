module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Representatives

/-!
# Locality, renaming and support

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {a : Unit ⊕ ℤ} {h g w z : World} {i : ℕ} {k : ℤ}

theorem plain_def (hw : w.val.2.1.n ≠ 0) :
    baseMachine.step ⟨true, a⟩ w = some (outcomes a w) := by
  rw [plain_step, ite_eq_right_iff.mpr (fun h => (hw h).elim)]

theorem present (h : baseMachine.step ⟨true, a⟩ w ≠ none) : w.val.2.1.n ≠ 0 :=
  fun e => h (by rw [plain_step, e, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]; rfl)

theorem entry_of_join (hh : h.val.2.1.n ≠ 0) (hj : Join h g w) :
    w.val.2.1.n = h.val.2.1.n := by
  have h₁ : (h.val.2.1.n = 0 ∨ g.val.2.1.n = 0) ∧ h.val.2.1.n + g.val.2.1.n = w.val.2.1.n := hj.2.1
  omega

theorem local_write (a : Unit ⊕ ℤ) : baseMachine.LocalAct ⟨true, a⟩ where
  safe defH hj := by
    rw [plain_def ((entry_of_join (present defH) hj).symm ▸ present defH)]
    exact Option.some_ne_none _
  frame dh hj he hm hb _ _ := by
    have hw := entry_of_join (present dh) hj
    rw [plain_def (hw.symm ▸ present dh)] at he
    cases he
    obtain ⟨_, _, _, _, wr⟩ := repr hm hb
    obtain ⟨_, _, fit⟩ := writes_split (hw.symm.trans wr.1) hj wr
    exact ⟨_, fit⟩
  move defH hj he hm hb ha hw fit hj₂ hd := by
    have e := entry_of_join (present defH) hj
    rw [plain_def (e.symm ▸ present defH)] at he
    cases he
    obtain ⟨rfl, i, v, hv, wr⟩ := repr hm hb
    obtain ⟨_, own, ownFit⟩ := writes_split (e.symm.trans wr.1) hj wr
    obtain rfl := join_cancel ownFit fit
    rw [w1 _ _ _ hj] at hw
    have fresh := Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hw).1, hd⟩
    rw [← w1 _ _ _ hj₂] at fresh
    obtain ⟨z, wz, hz⟩ := writes_frame hj₂ own (Finset.disjoint_singleton_left.mp fresh)
    rw [ActSig.supp_act] at ha
    exact ⟨z, _, hz, plain_def (by rw [wz.1]; omega), i, _, v, z, hv,
      Finset.disjoint_singleton_left.mp ha, Finset.disjoint_singleton_left.mp fresh, wz, rfl⟩

theorem localAct : ∀ a, model.mach.LocalAct a := by
  rintro ⟨f, arg⟩
  cases f
  · exact model.sched.localAct
  · exact local_write arg

theorem noInvent : model.mach.NoInvent := by
  rintro ⟨f, a⟩ w O eq o ho
  cases f
  · cases eq
    have small (b : Unit ⊕ Unit) : supp (𝔸 := ℤ) (Res.mk (∅ : Finset ℤ) (b, w)) ⊆ supp w := by
      have hb : supp (𝔸 := ℤ) b ⊆ ∅ := supp_subset (fun _ _ => by cases b <;> rfl)
      simp [Res.supp_mk, supp_prod, Finset.subset_empty.mp hb]
    rcases ho with rfl | rfl <;> exact (small _).trans Finset.subset_union_right
  · change Unit ⊕ ℤ at a
    change Set (Res ℤ (ℤ × World)) at O
    change baseMachine.step ⟨true, a⟩ w = _ at eq
    rw [plain_step] at eq
    split at eq
    · cases eq
    cases eq
    obtain ⟨i, k, v, z, hv, _, _, wr, rfl⟩ := ho
    rw [ActSig.supp_act]
    change supp (𝔸 := ℤ) (Res.mk {k} (k, z)) ⊆ supp (show Unit ⊕ ℤ from a) ∪ supp w
    rw [Res.supp_mk, supp_prod, supp_name, w1 _ _ _ wr.2, advance_supp]
    intro b hb
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_union.mp hb with hk | h
    · exact (hn hk).elim
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ ((Finset.mem_insert.mp (suppTicket hv h)).resolve_left
        (fun e => hn (Finset.mem_singleton.mpr e)))
    · exact Finset.mem_union_right _ h

theorem renameOutcome (π : FinPerm ℤ) {o : Res ℤ (ℤ × World)} (ho : o ∈ outcomes a w) :
    π • o ∈ outcomes (π • a) (π • w) := by
  obtain ⟨j, l, u, z, hu, ha, hw, hj, rfl⟩ := ho
  refine ⟨j, π l, π • u, π • z, ?_, ?_, ?_, ⟨hj.1, ?_⟩, ?_⟩
  · cases u with
    | inl _ => trivial
    | inr b => exact congrArg (fun v : Unit ⊕ ℤ => π • v) hu
  · exact fun h => ha (by simpa using supp_smul_subset h)
  · exact fun h => hw (by simpa using supp_smul_subset h)
  · have h := NomSepAlg.join_smul π hj.2
    rw [renameTicket, advance_smul] at h
    exact h
  · rw [Res.smul_mk, Finset.map_singleton]
    rfl

theorem equivariant : model.mach.Equivariant := by
  rintro π ⟨f, a⟩ w
  cases f
  · change some {o | o = Res.mk ∅ (Sum.inl (), π • w) ∨ o = Res.mk ∅ (Sum.inr (), π • w)} =
      some ((π • ·) '' {o : Res ℤ ((Unit ⊕ Unit) × World) |
        o = Res.mk ∅ (Sum.inl (), w) ∨ o = Res.mk ∅ (Sum.inr (), w)})
    congr 1
    ext o
    simp only [Set.mem_image, Set.mem_ofPred_eq, or_and_right, exists_or, exists_eq_left,
      Res.smul_mk, Finset.map_empty]
    exact or_congr eq_comm eq_comm
  · change Unit ⊕ ℤ at a
    change (if w.val.2.1.n = 0 then none else some (outcomes (π • (show Unit ⊕ ℤ from a)) (π • w))) =
      Option.map _ (if w.val.2.1.n = 0 then none else some (outcomes a w))
    split
    · rfl
    change some _ = some ((π • ·) '' outcomes a w)
    congr 1
    ext o
    exact ⟨fun h => ⟨π⁻¹ • o, by simpa using renameOutcome π⁻¹ h, smul_inv_smul π o⟩,
      fun ⟨_, h, e⟩ => e ▸ renameOutcome π h⟩

theorem progress (a : sig.Act) (w : World) : machine.step a w ≠ some ∅ := by
  intro he
  have ok := Machine.only_mem (show machine.step a w ≠ none by rw [he]; exact Option.some_ne_none _)
  obtain ⟨f, v⟩ := a
  cases f with
  | inr g =>
    cases g with
    | inhale _ => exact ok
    | exhale _ => exact ok
    | new => exact ok
    | observe s =>
      rw [show machine.step ⟨.inr (.observe s), v⟩ w = _ from Machine.only_step_of ok w] at he
      change orFault _ = some ∅ at he
      rw [orFault_eq_some he, orFault, ite_eq_left rfl] at he
      cases he
  | inl f =>
    cases f
    · have e : baseMachine.step ⟨false, ()⟩ w = some ∅ := (Machine.only_step_of ok w).symm.trans he
      have h := Option.some.inj ((model.flip_step () w).symm.trans e)
      exact Set.eq_empty_iff_forall_notMem.mp h _ (.inl rfl)
    · change Unit ⊕ ℤ at v
      have e : baseMachine.step ⟨true, v⟩ w = some ∅ := (alloc_step v w).symm.trans he
      have hw := present (a := v) (w := w) (by rw [e]; exact Option.some_ne_none _)
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hw
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℤ) v ∪ supp w)
      have hkw : k ∉ supp w := fun h => hk (Finset.mem_union_right _ h)
      obtain ⟨z, hz⟩ := can_write (v := .inl .leaf) hi hkw
      have h : Res.mk {k} (k, z) ∈ outcomes v w :=
        ⟨i, k, .inl .leaf, z, trivial, fun h => hk (Finset.mem_union_left _ h), hkw, hz, rfl⟩
      rw [Option.some.inj ((plain_def hw).symm.trans e)] at h
      exact h

end Proofs

end SSA.Refinement.Uniform
