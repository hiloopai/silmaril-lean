module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Take

/-! Independent extension of Neel Krishnaswami's *ssa-v2* §4.15, clause (I4).
    A raw chain consults the tokens and the table. To replay it with
    a different heap, that heap must join with the heaps in the table. -/

public section
universe u
namespace SSA.Pool.StageOccupied
open Nom SepAlg
open SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open SSA.V79f482db.SC.Pool (IsTake)
open SSA.Ve2a996fe.SC.Pool (LzSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}

theorem retake {l : MvLbl 𝔸 W Fml X} {h : W}
    (take : IsTake l) (edge : Move sem σ g l σ₁ g₁) (hc : Compatible σ h) :
    ∃ h₁, Move sem σ (h, g.2) l σ₁ (h₁, g₁.2) ∧ Compatible σ₁ h₁ :=
  Proofs.retake take edge hc

/-- Replay all takes on the same tables with the same token components. -/
theorem replay {h : W} (steps : RawChain sem σ g σ₁ g₁) (hc : Compatible σ h) :
    ∃ h₁, RawChain sem σ (h, g.2) σ₁ (h₁, g₁.2) ∧ Compatible σ₁ h₁ :=
  Proofs.replay steps hc

end SSA.Pool.StageOccupied
