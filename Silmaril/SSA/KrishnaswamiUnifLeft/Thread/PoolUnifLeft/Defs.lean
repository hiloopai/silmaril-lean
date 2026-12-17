module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Defs

/-!
# Infinite marked moves after a loop thread leaves the pool

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2* at
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`, `lean/SSA/SC/Thread/PoolUnifLeft.lean`.
See the [guide to (F0)](../../../../../docs/ssa/ssa-v2/krishnaswami-unif-left.md) for scope and provenance.
-/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-- The environment `E₀`, which takes no result on the right. -/
def Env.leftOnly (E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A)) : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A) where
  Q := E₀.Q
  part := E₀.part
  move x B N l acc x' := E₀.move x B N l acc x' ∧ ∀ s a r o, l ≠ MvLbl.cont s (Sum.inr a) r o

end SC.Pool

namespace Pool.Env
export _root_.SSA.SC.Pool.Env (leftOnly)
end Pool.Env

end SSA
