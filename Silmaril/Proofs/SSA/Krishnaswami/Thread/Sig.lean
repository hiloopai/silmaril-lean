module

public import Silmaril.SSA.Krishnaswami.Thread.Sig.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

theorem proof_pickSet_equivariant (π : FinPerm 𝔸) (E : ThrSet 𝔸) (w : W) :
    (π • ·) '' pickSet E w = pickSet (π • E) (π • w) := by
  ext o
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨π • i, Finset.mem_image_of_mem _ hi, ?_⟩
    change π • Res.mk ∅ (i, w) = _
    rw [Res.smul_mk]
    rfl
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    refine ⟨Res.mk ∅ (i, w), ⟨i, hi, rfl⟩, ?_⟩
    change π • Res.mk ∅ (i, w) = _
    rw [Res.smul_mk]
    rfl

theorem proof_withSched_equivariant {M : Machine 𝔸 S W} (h : M.Equivariant) :
    M.withSched.Equivariant := by
  rintro π ⟨k, v⟩ w
  cases k with
  | inl k => exact h π ⟨k, v⟩ w
  | inr k =>
    cases k with
    | pick => exact congrArg some (proof_pickSet_equivariant π v w).symm
    | fresh => exact congrArg some (newSet_equivariant (𝔸 := 𝔸) π w).symm
    | abort => rfl

end Machine

theorem ThrSet.proof_mem_supp {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {E : ThrSet 𝔸} {a : 𝔸}
    (h : Sum.inl a ∈ E.set) : a ∈ supp (𝔸 := 𝔸) E := by
  by_contra ha
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) E ∪ E.names)
  have hb1 : b ∉ supp (𝔸 := 𝔸) E := fun h => hb (Finset.mem_union_left _ h)
  have hb2 : b ∉ E.names := fun h => hb (Finset.mem_union_right _ h)
  have hfix : FinPerm.swap a b • E = E :=
    smul_eq_of_fixes_supp fun c hc =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hc)) (fun e => hb1 (e ▸ hc))
  have hmem : (Sum.inl b : Thr 𝔸) ∈ (FinPerm.swap a b • E).set := by
    rw [ThrSet.smul_set]
    refine Finset.mem_image.2 ⟨Sum.inl a, h, ?_⟩
    show (Sum.inl (FinPerm.swap a b a) : Thr 𝔸) = Sum.inl b
    rw [FinPerm.swap_apply_left]
  rw [hfix] at hmem
  exact hb2 (Finset.mem_biUnion.2 ⟨Sum.inl b, hmem, Finset.mem_singleton_self b⟩)

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

theorem proof_withSched_noInvent {M : Machine 𝔸 S W} (h : M.NoInvent) : M.withSched.NoInvent := by
  rintro ⟨k, v⟩ w O hstep o ho
  rw [ActSig.supp_act]
  cases k with
  | inl k =>
    have := h ⟨k, v⟩ w O hstep o ho
    rwa [ActSig.supp_act] at this
  | inr k =>
    cases k with
    | pick =>
      change ThrSet 𝔸 at v
      obtain rfl : pickSet v w = O := Option.some.inj hstep
      obtain ⟨i, hi, rfl⟩ := ho
      refine ((Res.supp_mk ∅ _).trans
        ((Finset.sdiff_empty).trans (supp_prod _ _))).subset.trans ?_
      refine Finset.union_subset_union_left ?_
      cases i with
      | inl a =>
        refine (supp_subset (t := {a}) fun π hπ => ?_).trans ?_
        · show (Sum.inl (π a) : Thr 𝔸) = Sum.inl a
          rw [hπ a (by simp)]
        · exact Finset.singleton_subset_iff.2 (ThrSet.proof_mem_supp hi)
      | inr u => exact (supp_subset (t := ∅) fun π _ => rfl).trans (Finset.empty_subset _)
    | fresh =>
      obtain rfl : newSet (𝔸 := 𝔸) w = O := Option.some.inj hstep
      exact (newSet_supp ho).trans Finset.subset_union_right
    | abort => cases hstep

end Machine

end SSA
