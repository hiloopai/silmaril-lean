module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed3.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸]

variable [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

/-- The configuration `(σs, w)` of the scheduler and the pool `σ` beside `g` are related, knowing `D`. -/
structure RelRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σs : St 𝔸 S X) (w : W) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the same threads, trees and table -/
  corr : Corr t₀ D σs σ
  /-- the state of the model is the product of all the parts and `g` -/
  whole : ∃ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ)
  /-- each thread is safe with its part, and a child does not return -/
  safe : ∀ t c p, σ.pool.val t = some (c, p) →
    M.SafeDRev sem (mainPost t₀ t) (σ.stopPost sem t) D c p
  /-- the ids of the run tokens of the whole are known: a new thread gets an id that has no run
  token -/
  runs : ∀ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

end Pool

end SSA
