module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBack.Thms

/-! Silmaril's independent comparison of Neel Krishnaswami's two SC invariants.
See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool.Comparison

open _root_.SSA.Pool Nom
open _root_.SSA.SC.Pool (LibSt)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}

theorem proof_invariant_iff :
    V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE ↔
      BackInv sem own G gh D σ x gL gE ∧ x.seen ⊆ D := by
  constructor
  · intro h
    exact ⟨by cases h; constructor <;> assumption, h.seenD⟩
  · rintro ⟨h, hD⟩
    have hG := h.seenG
    have he := h.seenEnv
    cases h
    constructor <;> assumption

end SSA.V6807f849.SC.Pool.Comparison
