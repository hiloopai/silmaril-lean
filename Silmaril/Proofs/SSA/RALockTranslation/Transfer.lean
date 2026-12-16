module

public import Silmaril.SSA.RALockTranslation.Transfer.Defs

/-! Separate acquire and release in Neel Krishnaswami's RA machine.
This Silmaril protocol reserves the designated lock view, keeping the
thread key throughout. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] {i : Srt} {P G : Set (Heap A)} {t d : Finset A}

omit [Infinite A] in
theorem supports_transfer (src dst : A) :
    Supports (↑({src, dst} : Finset A) : Set A) (transfer El src dst) := by
  intro π hf
  unfold transfer
  rw [Tree.smul_bind]
  congr 1
  · unfold memOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    exact congrArg (β := Tree (raLockSig A (Val A) El).R A)
      (fun a => memOp El ⟨.fork, a⟩) (hf src (by simp))
  funext n
  unfold memOp
  erw [Tree.smul_op (S := raLockSig A (Val A) El)]
  change memOp El (⟨.join, (π dst, π (π⁻¹ n))⟩ : (raSig A (Val A)).Act) = _
  rw [hf dst (by simp), FinPerm.apply_inv_self]
  rfl

omit [Infinite A] in
theorem supports_reserve (l : A) : Supports (↑({l} : Finset A) : Set A) (reserve l) := by
  exact supports_scA (s := ∅) (fun _ _ _ => rfl) l

/-- Move just h from src to dst. The donor keeps k and the receiver
keeps j. The partition is logical and the tree is independent of it. -/
theorem transfer_triple (src dst : A) (h k j : Heap A) (sep : Disjoint h.dom k.dom) :
    (raLockM A (Val A) El).Triple (transfer El src dst)
      (star (scA src (h.union k).val) (scA dst j.val))
      (starPost {r : Unit × WStore A (Val A) | r.2 ∈ scA dst (h.union j).val} (scA src k.val)) := by
  have split : ∀ a, h.val a = none ∨ k.val a = none := by
    intro a
    by_cases ha : h.val a = none
    · exact .inl ha
    exact .inr (not_ne_iff.mp fun e => Finset.disjoint_left.mp sep ((h.hdom a).mpr ha) ((k.hdom a).mpr e))
  have hs (m : Heap A) := funSupports_of_dom (σ := m.val) fun a ha => (m.hdom a).mpr ha
  have hf := supports_unsyncPost (hs h) (hs k) src
  have hu := supports_scA (hs j) dst
  have hr := supports_scA (hs k) src
  have hh := supports_snd_mem (B := Unit) (supports_scA (hs (h.union j)) dst)
  have hf' := supports_starPost hf hu
  have hh' := supports_starPost hh hr
  rw [← Finset.coe_union] at hf' hh'
  refine Triple.bind raLockM_equivariant (Tree.supports_op (supp_supports _)) hf' hh'
    (Triple.frame hf hu (raLockM_triple (raW_triple_unsync split))) ?_
  rintro n w ⟨p, q, ⟨r, t, hm, hk, hj⟩, hq, hj'⟩
  obtain ⟨u, hu, hv⟩ := join_assoc (join_comm hj) hj'
  exact (Triple.frame hh hr (raLockM_triple (raW_triple_sync (σ₁ := h.val) (σ₂ := j.val))))
    w ⟨u, t, ⟨r, q, hm, hq, hu⟩, hk, join_comm hv⟩

omit [Infinite A] in
private theorem union_empty (h : Heap A) : (h.union Heap.empty).val = h.val :=
  funext fun _ => hunion_left rfl

omit [Infinite A] in
/-- Combine finite support bounds for two separated heap predicates. -/
theorem supports_owned {P G : Set (Heap A)} (hp : Supports (↑t : Set A) P)
    (hg : Supports (↑d : Set A) G) : Supports (↑(t ∪ d) : Set A) (star P G) := by
  refine supports_set fun π hf _ ⟨p, g, h, k, hj⟩ => ?_
  exact ⟨π • p, π • g, hp.smul_mem (fun a ha => hf a (Finset.mem_union_left _ ha)) h,
    hg.smul_mem (fun a ha => hf a (Finset.mem_union_right _ ha)) k, NomSepAlg.join_smul π hj⟩

/-- Open a critical section without changing the key used by private
code. The lock view itself is now a separately owned resource. -/
theorem borrow_triple (f : Fam A (El i) (WStore A (Val A))) (l τ : A)
    (take : ∀ a, f.sat a ⊆ pre l G) (hp : Supports (↑t : Set A) P) (hg : Supports (↑d : Set A) G) :
    (raLockM A (Val A) El).Triple (borrow f l τ) (pre τ P)
      (starPost {z : Unit × WStore A (Val A) | z.2 ∈ pre τ (star P G)} (reserve l)) := by
  have hpre := supports_pre τ hp
  have ht := supports_snd_mem (B := Unit) (supports_pre τ (supports_owned hp hg))
  have hq := supports_starPost ht (supports_reserve l)
  rw [← Finset.coe_union] at hq
  refine Triple.bind raLockM_equivariant (Tree.supports_op (supp_supports _)) (supports_inhalePost f hpre)
    hq (triple_take f hpre) ?_
  rintro e w ⟨r, p, hr, ⟨h, hh, hw⟩, hj⟩
  obtain ⟨k, hk, hc⟩ := take e hr
  have tr := transfer_triple (El := El) l τ k Heap.empty h (Finset.disjoint_empty_right _)
  rw [union_empty] at tr
  have hu := funSupports_of_dom (σ := (k.union h).val) fun a ha => ((k.union h).hdom a).mpr ha
  have hm := supports_starPost (supports_snd_mem (B := Unit) (supports_scA hu τ)) (supports_reserve l)
  rw [← Finset.coe_union] at hm
  refine (Triple.conseq raLockM_equivariant hm hq tr Set.Subset.rfl ?_) w ⟨r, p, hc, hw, hj⟩
  rintro _ ⟨p', r', hp', hr', hj'⟩
  exact ⟨p', r', ⟨k.union h, ⟨h, k, hh, hk, join_comm (separate hc hw hj).2⟩, hp'⟩, hr', hj'⟩

/-- Release to the designated key, given ownership of its reserved
view and a partition restoring the family. No premise about the
order in which locks were acquired. -/
theorem returnLock_triple (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    (hd : f.Determinate) (give : pre l G ⊆ f.sat e) (hp : Supports (↑t : Set A) P) :
    (raLockM A (Val A) El).Triple (returnLock f l τ)
      (star (pre τ (star P G)) (reserve l)) {q | q.2 ∈ pre τ P ∧ q.1 = e} := by
  have hpre := supports_pre τ hp
  have hpost := supports_eq_and hpre e
  simp only [and_comm (a := _ = e)] at hpost
  rintro w ⟨p, q, ⟨m, ⟨h, k, hh, hk, hj⟩, hw⟩, hr, hj'⟩
  obtain ⟨sep, rfl⟩ := Heap.join_iff.mp (join_comm hj)
  have tr := transfer_triple (El := El) τ l k h Heap.empty sep
  rw [union_empty] at tr
  have hs (a : Heap A) := funSupports_of_dom (σ := a.val) fun x hx => (a.hdom x).mpr hx
  have ht := supports_starPost (supports_snd_mem (B := Unit) (supports_scA (hs k) l))
    (supports_scA (hs h) τ)
  rw [← Finset.coe_union] at ht
  refine (Triple.bind raLockM_equivariant (supports_transfer τ l) ht hpost tr ?_) w ⟨p, q, hw, hr, hj'⟩
  rintro _ z ⟨r, p', hc, hp', hj''⟩
  exact (Triple.withTake (triple_exhale (M₀ := raW A (Val A)) WStore.w1 hd e hpre).1)
    z ⟨r, p', give ⟨k, hk, hc⟩, ⟨h, hh, hp'⟩, hj''⟩

end SSA.RALockTranslation.Proofs
