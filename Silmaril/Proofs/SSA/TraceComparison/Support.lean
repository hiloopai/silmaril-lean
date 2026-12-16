module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Thms

/-! A fresh transposition upgrades a bound for a single segment
to a uniform bound on a supported family of segments. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace TraceProofs

private theorem orbit_bound {Z : Type*} [Nominal 𝔸 Z] {z : Z} {C D : Finset 𝔸}
    (h : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → supp (π • z) ⊆ C) : supp z ⊆ D := by
  intro a ha
  by_contra hn
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (C ∪ D)
  have hfix : ∀ i ∈ D, FinPerm.swap a b i = i := by
    intro i hi
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hi))
      (fun e => hb (Finset.mem_union_right C (e ▸ hi)))
  have hm : b ∈ supp ((FinPerm.swap a b) • z) := by
    simpa only [mem_supp_smul, FinPerm.swap_inv, FinPerm.swap_apply_right] using ha
  exact hb (Finset.mem_union_left D (h _ hfix hm))

theorem nsupp_iff {δ : DeadAt 𝔸 P L} (s : Finset 𝔸) (f : X → NSeg δ Y) :
    NSupp s (fun x p => (f x).1 p) ↔ ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p,
      (f (π • x)).1 (π • p) = Obs.img (π • ·) (π • ·) ((f x).1 p) := by
  constructor
  · intro hf π hπ x p
    have e := ext_smul hf hπ (Res.mk ∅ (x, p))
    rw [Res.smul_mk, Finset.map_empty] at e
    change ext _ (Res.mk ∅ (π • x, π • p)) = _ at e
    simpa only [ext_mk hf (Finset.disjoint_empty_left s), nuO_empty] using e
  intro h
  have stable (x : X) (p : P) (π : FinPerm 𝔸)
      (hf : ∀ a ∈ s ∪ (supp x ∪ supp p), π a = a) :
      (f x).1 p = Obs.img (π • ·) (π • ·) ((f x).1 p) := by
    have e := h π (fun a ha => hf a (Finset.mem_union_left _ ha)) x p
    have hx : π • x = x := smul_eq_of_fixes_supp fun a ha =>
      hf a (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
    have hp : π • p = p := smul_eq_of_fixes_supp fun a ha =>
      hf a (Finset.mem_union_right _ (Finset.mem_union_right _ ha))
    rwa [hx, hp] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ x p m o he
    rw [h π hπ]
    exact ⟨o, he, rfl⟩
  · intro π hπ x p d hd
    rw [h π hπ]
    exact ⟨d, hd, rfl⟩
  · intro π hπ x p hi
    rw [h π hπ]
    exact hi
  · intro x p m o he
    obtain ⟨t, ht⟩ := (f x).2.supp
    refine orbit_bound (C := t ∪ (supp Pt.pt.{0} ∪ supp p)) fun π hf =>
      ht.supp_ex Pt.pt p m _ ?_
    change (m, π • o) ∈ ((f x).1 p).ex
    rw [stable x p π hf]
    exact ⟨o, he, rfl⟩
  · intro x p d hd
    obtain ⟨t, ht⟩ := (f x).2.supp
    refine orbit_bound (C := t ∪ (supp Pt.pt.{0} ∪ supp p)) fun π hf =>
      ht.supp_dead Pt.pt p _ ?_
    change π • d ∈ ((f x).1 p).dead
    rw [stable x p π hf]
    exact ⟨d, hd, rfl⟩

end TraceProofs
end SSA.Seg
