module

public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTokNamed.lean
   Revision cd7d3314710bc0bb2a140bbb4a6c12b79718d731. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- The formula names every atom in the tokens of each part satisfying it.
The world component may contain additional names. -/
def TokNamed (sem : Fml → Set (Part 𝔸 W Fml)) : Prop :=
  ∀ (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → supp (𝔸 := 𝔸) p.2 ⊆ supp φ

/-- Renaming one summand while fixing its owned names preserves compatibility
with the other summand. The resulting whole may change. -/
def ValSwap (own : W → Finset 𝔸) : Prop :=
  ∀ (h g z : W) (π : FinPerm 𝔸), Join h g z → (∀ a ∈ own g, π a = a) → ∃ z', Join h (π • g) z'

end SSA.Pool

namespace SSA.SC.Pool
export _root_.SSA.Pool (TokNamed ValSwap)
end SSA.SC.Pool
