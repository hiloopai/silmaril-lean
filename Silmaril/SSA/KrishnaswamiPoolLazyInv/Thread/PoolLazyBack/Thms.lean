module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The relation with the invariants is what it says of the target, and the invariants. -/
theorem LzBack.iff {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} :
    LzBack M sem E fz own G bs gh D σ g x D' σ' x' ↔
      LzBackT M sem E fz bs gh D σ g x D' σ' x' ∧
        BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
          (E.part x.env.env) :=
  LzBack.proof_iff

end SSA.V4648594c.SC.Pool
