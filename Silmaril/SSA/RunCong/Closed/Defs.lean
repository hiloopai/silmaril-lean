module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms

/-!
# Closed pools on runs

Neel Krishnaswami, *ssa-v2*, concurrent refinement §4.15, stage 2, row 7
(`212a869c4e9041f8e76f2ae708ad5dfabe25f039`). Independent Silmaril formulation.
-/

@[expose] public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Krishnaswami's scheduler correspondence with (R) at the current pool.
The indexed return post belongs to the main thread. The frame never moves. -/
structure RelRuns (M : Machine A S W) (sem : F → Set (Part A W F))
    (Q : Finset A → Set (X × Part A W F)) (t : A) (g : Part A W F)
    (D : Finset A) (st : St A S X) (w : W) (σ : Cfg A S W F X) : Prop where
  corr : Corr t D st σ
  whole : ∃ τ : Tok A F, FitsAt sem σ g (w, τ)
  valid : Valid M sem (Env.still X g) Q (fun _ => ∅) t (D, σ, .unit)
  runs : ∀ τ : Tok A F, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

/-- The stationary pool's three observations in the successful branch of
`Machine.outPlus`. Exits retain exactly the binders of the witnessing run. -/
def closedPlus (M : Machine A S W) (sem : F → Set (Part A W F)) (t : A)
    (g : Part A W F) (D : Finset A) (σ : Cfg A S W F X) :
    Set (Option (Option (Res A (X × W)))) := {o | match o with
  | some (some r) => ∃ B D' σ' x p w' τ', RunG M sem g D σ B D' σ' ∧
      σ'.pool.dom = ∅ ∧ σ'.out.val t = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
      r = Res.mk B (x, w')
  | some none => DivAt M sem (Env.still X g) D σ .unit .unit
  | none => StuckAt M sem (Env.still X g) D σ .unit .unit}

end SSA.Pool
