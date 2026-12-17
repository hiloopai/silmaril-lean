module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Comparison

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

/-- Exact domain-growth test for a fixed target. A target stand-in now
known in the source must already come from the old liberal observer. -/
theorem LzBack.enlarge_iff {gh : BkGh 𝔸} {D D₁ D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h : LzBack M sem E fz own G bs gh D σ g x D' σ' x') (hD : D ⊆ D₁) :
    LzBack M sem E fz own G bs gh D₁ σ g x D' σ' x' ↔ x'.free ∩ D₁ ⊆ x.env.free :=
  LzBack.proof_enlarge_iff h hD

end SSA.V35c1ddb8.SC.Pool
