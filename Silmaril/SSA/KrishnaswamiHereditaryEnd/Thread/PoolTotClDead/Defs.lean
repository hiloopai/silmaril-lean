module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClInv.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClDead.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Something of the level `n` is waited for: a thread of the pool whose run token has a formula
of the level `n`, or a held cell of a formula of the level `n` in the part of a thread of the
pool. -/
def Awaited (lvl : Fml → ℕ) (σ : Cfg 𝔸 S W Fml X) (n : ℕ) : Prop :=
  (∃ a c p Qf, σ.pool.val a = some (c, p) ∧ σ.tok.val a = some Qf ∧ lvl Qf = n) ∨
    ∃ j c p ℓ cl, σ.pool.val j = some (c, p) ∧ p.2.2.1.val ℓ = some cl ∧ cl.held = true ∧
      lvl cl.fml = n

end SC.Pool

end SSA
