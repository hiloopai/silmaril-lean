module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotDiv.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

variable {D : Finset 𝔸}

variable {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem LeRet.proof_td_not_le_bot_of_tot (hst : HasStart S X sem D p)
    (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) : ¬ LeRet M sem D c ⊥ p := by
  intro h
  obtain ⟨E, _, D₁, q, t, T, o, hD, hK, hF⟩ := hst
  exact hs.not_div hD T t o q (h.div_of_le_bot hD hK (fits_one_iff.1 hF))

end Pool

end SSA
