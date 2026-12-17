module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Defs

/- Independent Silmaril proof (2026-12-17) for the initial target of (S6) in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15.
   SC/Thread/PoolLazyBack at 4648594c6300d96144a76f874f32d20dd76526cc.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V4648594c.SC.Pool.Entry

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok stripTok_empty markHeld_empty LibSt)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X Y Z : Type u}

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

/-- Facts about the lazy rest at entry. The two *parts* have supports avoiding
waiting names. Trees of the rest can still use those names. -/
structure AtEntry {Q : Type u} (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) : Prop where
  table : x.pool.toTbl = Tbl.nil
  outbox : x.pool.out = FMap.empty
  parked : x.park = emp
  privateKeys : x.priv = ∅
  history : x.bound = []
  product : BigJoin (x.pool.part (stripTok x.env.priv x.env.prod)) x.pool.slots x.prod
  supportsProd : Supports (↑(x.seen \ x.wait) : Set 𝔸) x.prod
  supportsShown : Supports (↑(x.seen \ x.wait) : Set 𝔸) (stripTok x.env.priv x.env.prod)

end SSA.V4648594c.SC.Pool.Entry
