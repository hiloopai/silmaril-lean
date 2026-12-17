module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Measure.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotDiv.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

section Inv

variable (M sem lvl)

/-- An ordinal bound for one live thread at a reservation contained in the pool’s. -/
def TotAt (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (α : Ordinal.{u}) : Prop :=
  ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ),
    D₀ ⊆ D ∧ M.SafeDTORev True sem lvl α Q Sp D₀ c p m O

/-- Assign a bound to every live thread, allowing separate locksets and postconditions. -/
def GoodTot (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (Rk : 𝔸 → Ordinal.{u}) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → TotAt M sem lvl D c p (Rk t)

end Inv

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

/-- Knowledge may grow without increasing the thread’s rank. -/
theorem TotAt.mono {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {α : Ordinal.{u}}
    (h : TotAt M sem lvl D c p α) (hD : D ⊆ D') : TotAt M sem lvl D' c p α := by
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs⟩ := h
  exact ⟨Q, Sp, D₀, m, O, hD₀.trans hD, hs⟩

/-- Enlarge the reservation without changing any rank. -/
theorem GoodTot.mono (h : GoodTot M sem lvl D σ Rk) (hD : D ⊆ D') : GoodTot M sem lvl D' σ Rk :=
  fun t c p ht => (h t c p ht).mono hD

/-- An observer move preserves the live ranks. -/
theorem GoodTot.move {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hG : GoodTot M sem lvl D σ Rk) (h : Move sem σ g l σ' g') : GoodTot M sem lvl D σ' Rk := by
  cases h <;> exact hG

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (TotAt GoodTot)

namespace TotAt
export _root_.SSA.Pool.TotAt (mono)
end TotAt

namespace GoodTot
export _root_.SSA.Pool.GoodTot (mono move)
end GoodTot
end SSA.SC.Pool
