module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotBelow.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

@[expose] public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotBelow TotClBelow)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Run validity at every part. When a start exists, either unfold the total
step or replace a prefix under bind, at a strictly smaller ordinal. -/
def TotClO (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (α : Ordinal.{u}) : SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p ∧
    (HasStart S X sem D p → ∃ β, ∃ _ : β < α,
      M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D c p m O ∨
      ∃ (Y : Type u) (_ : Nominal 𝔸 Y) (c₀ c₀' : Tree (thrSigF 𝔸 Fml S).R Y)
        (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (D₁ : Finset 𝔸),
        c = c₀.bind k ∧ D ⊆ D₁ ∧ FunSupports (↑D₁ : Set 𝔸) k ∧ LeRet M sem D₁ c₀ c₀' p ∧
          TotClO M sem lvl β Q Sp D₁ (c₀'.bind k) p m O)
termination_by α

/-- Guarded hereditary total safety at some ordinal stage. -/
def TotCl (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) :
    SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O => ∃ α, TotClO M sem lvl α Q Sp D c p m O

end SSA.V5f8fd950.SC.Pool
