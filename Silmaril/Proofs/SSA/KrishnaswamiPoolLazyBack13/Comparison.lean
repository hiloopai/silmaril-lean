module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBack.Defs

/-! Independent Silmaril comparison (2026-12-17) for Neel Krishnaswami's
SC backward relation at 35c1ddb8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem LzBack.proof_enlarge_iff {gh : BkGh 𝔸} {D D₁ D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h : LzBack M sem E fz own G bs gh D σ g x D' σ' x') (hD : D ⊆ D₁) :
    LzBack M sem E fz own G bs gh D₁ σ g x D' σ' x' ↔ x'.free ∩ D₁ ⊆ x.env.free := by
  constructor
  · rintro ⟨pre, _, _, _, _, lib, _⟩ a ha
    obtain ⟨hf, hk⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp (lib.free.2.1 hf) with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp h).2 hk).elim
  · intro keep
    obtain ⟨pre, eq, pr, pool, tbl, lib, inv, frame, dom, fit⟩ := h
    refine ⟨pre, eq, pr, pool, tbl, { lib with free := ?_ },
      { inv with seenD := inv.seenD.trans hD, pcD := inv.pcD.trans hD }, frame,
      dom.trans (Finset.union_subset_union hD subset_rfl), fit⟩
    refine ⟨lib.free.1, ?_, ?_⟩
    · intro a ha
      by_cases hk : a ∈ D₁
      · exact Finset.mem_union_left _ (keep (Finset.mem_inter.mpr ⟨ha, hk⟩))
      rcases Finset.mem_union.mp (lib.free.2.1 ha) with hl | hr
      · exact Finset.mem_union_left _ hl
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hk⟩)
    · intro a ha
      obtain ⟨hu, hk⟩ := Finset.mem_sdiff.mp ha
      exact lib.free.2.2 (Finset.mem_sdiff.mpr ⟨hu, fun h => hk (hD h)⟩)

end SSA.V35c1ddb8.SC.Pool
