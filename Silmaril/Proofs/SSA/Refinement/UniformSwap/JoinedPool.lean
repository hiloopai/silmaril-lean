module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.JoinedTree
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms

/-!
# Live ancestry in a pool of joined forks

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

namespace Proofs

variable {W : Type u}

abbrev Jobs (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) :=
  FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)

/-- Each live non-root thread has a run token and a live parent of
smaller generation that still owes its join. -/
structure Family (t : 𝔸) (L : Jobs 𝔸 S W Fml X) (K : FMap 𝔸 Fml)
    (B : 𝔸 → Finset 𝔸) (d : 𝔸 → ℕ) : Prop where
  code : ∀ i w r, L.val i = some (w, r) → Joined (B i) w
  token : ∀ i ∈ L.dom, i ≠ t → i ∈ K.dom
  parent : ∀ i ∈ L.dom, i ≠ t → ∃ j ∈ L.dom, i ∈ B j ∧ d j < d i

namespace Family

variable {t s : 𝔸} {L : Jobs 𝔸 S W Fml X} {K : FMap 𝔸 Fml} {B : 𝔸 → Finset 𝔸} {d : 𝔸 → ℕ}
  (h : Family t L K B d)

include h

private theorem root {i : 𝔸} (hi : i ∈ L.dom) : t ∈ L.dom := by
  generalize e : d i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases same : i = t
    · exact same ▸ hi
    obtain ⟨j, hj, _, less⟩ := h.parent i hi same
    exact ih _ (e ▸ less) hj rfl

private theorem edit {w r V} (hs : s ∈ L.dom) (hw : Joined V w)
    (keep : ∀ i ∈ L.dom, i ≠ t → i ∈ B s → i ∈ V) :
    Family t (L.insert s (w, r)) K (Function.update B s V) d := by
  have dom : (L.insert s (w, r)).dom = L.dom := by rw [FMap.dom_insert, Finset.insert_eq_of_mem hs]
  constructor
  · intro i y p val
    by_cases eq : i = s
    · subst i
      rw [FMap.val_insert_self] at val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj val)
      rw [Function.update_self]
      exact hw
    · rw [FMap.val_insert_of_ne _ eq] at val
      rw [Function.update_of_ne eq]
      exact h.code _ _ _ val
  · rw [dom]
    exact h.token
  · rw [dom]
    intro i hi ne
    obtain ⟨j, hj, child, rank⟩ := h.parent i hi ne
    refine ⟨j, hj, ?_, rank⟩
    by_cases eq : j = s
    · subst j
      rw [Function.update_self]
      exact keep i hi ne child
    · rw [Function.update_of_ne eq]
      exact child

private theorem erase (empty : B s = ∅) : Family t (L.erase s) K B d := by
  constructor
  · intro i w r val
    have ne := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some val)).1
    rw [FMap.val_erase_of_ne _ ne] at val
    exact h.code _ _ _ val
  · intro i hi ne
    exact h.token _ (Finset.mem_of_mem_erase hi) ne
  · intro i hi ne
    obtain ⟨j, hj, child, rank⟩ := h.parent i (Finset.mem_of_mem_erase hi) ne
    have diff : j ≠ s := by rintro rfl; simp [empty] at child
    exact ⟨j, Finset.mem_erase.mpr ⟨diff, hj⟩, child, rank⟩

private theorem dropToken (gone : s ∉ L.dom) : Family t L (K.erase s) B d := by
  refine ⟨h.code, ?_, h.parent⟩
  intro i hi ne
  exact Finset.mem_erase.mpr ⟨fun e => gone (e ▸ hi), h.token i hi ne⟩

private theorem add {i : 𝔸} {w r Q} (new : i ∉ L.dom) (hs : s ∈ L.dom) (debt : i ∈ B s)
    (hw : Joined ∅ w) : Family t (L.insert i (w, r)) (K.insert i Q)
      (Function.update B i ∅) (Function.update d i (d s + 1)) := by
  have diff : ∀ j ∈ L.dom, j ≠ i := fun j hj e => new (e ▸ hj)
  constructor
  · intro j y p val
    by_cases eq : j = i
    · subst j
      rw [FMap.val_insert_self] at val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj val)
      rw [Function.update_self]
      exact hw
    · rw [FMap.val_insert_of_ne _ eq] at val
      rw [Function.update_of_ne eq]
      exact h.code _ _ _ val
  · intro j hj ne
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h.token _ hj ne)
  · intro j hj ne
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨s, Finset.mem_insert_of_mem hs, ?_, ?_⟩
      · rwa [Function.update_of_ne (diff s hs)]
      · rw [Function.update_of_ne (diff s hs), Function.update_self]
        exact Nat.lt_succ_self _
    · obtain ⟨k, hk, child, rank⟩ := h.parent j hj ne
      refine ⟨k, Finset.mem_insert_of_mem hk, ?_, ?_⟩
      · rwa [Function.update_of_ne (diff k hk)]
      · rwa [Function.update_of_ne (diff k hk), Function.update_of_ne (diff j hj)]

end Family

end Proofs

end SSA.Pool.UniformSwap
