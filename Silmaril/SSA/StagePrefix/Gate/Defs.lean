module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Attach the gate flag without changing the underlying system state. -/
def flagged {Q : Type u} (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q) (b : Bool) :
    Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q × Bool :=
  (r.1, r.2.1, r.2.2, b)

/-- Every feedback that was pending still has a key. Along observer moves
keys can only be removed and a surviving result cannot change. -/
def KeepsFeedback (σ ρ : Cfg 𝔸 S W Fml (Y ⊕ A)) : Prop :=
  ∀ t a p, σ.out.val t = some (.inr a, p) → t ∈ ρ.out.dom

end SSA.Pool.StagePrefix
