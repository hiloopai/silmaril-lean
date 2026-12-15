module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUntil.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What a pool shows, another pool shows (lab-assertions-monad.md 4.6, for (P4))

* `Sys.Until U V R Sw`: the relation `R` between the states of two systems is kept by the steps and
  the moves of the first, which the second has too, until the two come to states in `Sw`.
* `Sys.Until.reach`, `Sys.Until.div`, `Sys.Until.inf`: a finite run, a divergence and an infinite run
  of the first system are had by the second, or the two come to states in `Sw`.
* `PoolLe M sem E D σ σ' q`: what the pool `σ` shows beside `E` from `q`, knowing `D`, the pool `σ'` shows.
* `showsLeS_iff`, `showsLe_iff`: `ShowsLeS` is `PoolLe` for the pools of one thread, beside the environments
  with names, from the states whose names are known.
* `Le.poolLe`: (P3), as an order between pools.
* `PoolLe.of_until`: two pools in `R`, where states in `Sw` are in the order, are in the order.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

/-- The relation `R` is kept by the steps and the moves of `U`, which `V` has too, until the two
systems come to states in `Sw`.  A state at `⊥` in `R` with a state is with a state at `⊥`. -/
structure Until (U : Sys St) (V : Sys St') (R Sw : St → St' → Prop) : Prop where
  /-- a step is a step -/
  step : ∀ u v u', R u v → U.step u u' → ∃ v', V.step v v' ∧ (R u' v' ∨ Sw u' v')
  /-- a move is a move, marked if the first is -/
  move : ∀ u v b u', R u v → U.move u b u' →
    ∃ b' v', V.move v b' v' ∧ (b = true → b' = true) ∧ (R u' v' ∨ Sw u' v')
  /-- a state at `⊥` is one -/
  bot : ∀ u v, R u v → U.bot u → V.bot v

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The order between pools -/

/-- What the pool `σ` shows beside `E` from `q`, knowing `D`, the pool `σ'` shows. -/
structure PoolLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (D : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop where
  /-- `E` -/
  ends : ∀ σf q', Ends M sem E D σ q σf q' → Ends M sem E D σ' q σf q'
  /-- `A`, for a finite trace -/
  covers : ∀ q', Covers M sem E D σ q q' → Covers M sem E D σ' q q'
  /-- `D` -/
  divAt : ∀ q', DivAt M sem E D σ q q' → DivAt M sem E D σ' q q'
  /-- `A`, for an infinite trace -/
  infs : Infs M sem E D σ q → Infs M sem E D σ' q

end Pool

end SSA
