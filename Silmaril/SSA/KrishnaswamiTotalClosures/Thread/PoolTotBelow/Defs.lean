module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotBelow.lean
   Revision 18441d559317ae12b4923737e10daf7ca64b1f30. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A return refinement at the given part of one totally safe upper tree. The upper
tree may use additional names. -/
def TotBelow (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (Q : PostT 𝔸 W Fml X) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  ∃ (D₁ : Finset 𝔸) (w : Tree (thrSigF 𝔸 Fml S).R X), D ⊆ D₁ ∧ LeRet M sem D₁ c w p ∧
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D₁ w p m O

/-- Ordinal stages of hereditary closure. Require run validity at this reservation
and use a smaller stage for the total clause or for a replacement under bind. -/
def TotClO (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (α : Ordinal.{u}) : SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p ∧
    ∃ β, ∃ _ : β < α,
      M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D c p m O ∨
      ∃ (Y : Type u) (_ : Nominal 𝔸 Y) (c₀ c₀' : Tree (thrSigF 𝔸 Fml S).R Y)
        (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (D₁ : Finset 𝔸),
        c = c₀.bind k ∧ D ⊆ D₁ ∧ FunSupports (↑D₁ : Set 𝔸) k ∧ LeRet M sem D₁ c₀ c₀' p ∧
          TotClO M sem lvl β Q Sp D₁ (c₀'.bind k) p m O
termination_by α

/-- Hereditary closure of threadwise total safety under return refinement of a prefix. -/
def TotCl (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) :
    SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O => ∃ α, TotClO M sem lvl α Q Sp D c p m O

/-- Refine a prefix under a supported continuation, using relation `R` upstairs. -/
def TotClBelow (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (R : SafeRelDT 𝔸 S W Fml X) : SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ (Y : Type u) (_ : Nominal 𝔸 Y) (c₀ c₀' : Tree (thrSigF 𝔸 Fml S).R Y)
    (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (D₁ : Finset 𝔸),
    c = c₀.bind k ∧ D ⊆ D₁ ∧ FunSupports (↑D₁ : Set 𝔸) k ∧ LeRet M sem D₁ c₀ c₀' p ∧
      R Q Sp D₁ (c₀'.bind k) p m O

end SC.Pool

end SSA
