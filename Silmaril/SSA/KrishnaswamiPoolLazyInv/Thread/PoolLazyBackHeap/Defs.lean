module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackHeap.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Cfg
export _root_.SSA.V35c1ddb8.SC.Pool.Cfg (part_tok_fst)
end Cfg

namespace FMap
export _root_.SSA.V35c1ddb8.SC.Pool.FMap (smul_val_fix)
end FMap

export _root_.SSA.V35c1ddb8.SC.Pool (LIx RIx bigJoin_fst)

namespace LIx
export _root_.SSA.V35c1ddb8.SC.Pool.LIx (fam old rst src)
end LIx

namespace LockE
export _root_.SSA.V35c1ddb8.SC.Pool.LockE (part_of_isHeld)
end LockE

namespace RIx
export _root_.SSA.V35c1ddb8.SC.Pool.RIx (fam lib orest ph r0 srest tgt)
end RIx

variable {𝔸 : Type u} [DecidableEq 𝔸]

/-- Where a part of the source side is in the target.  `Pc`: the entries that the pool made; `priv`: the
entries that the rest made; `thD`: the names of the threads of the table of the pool. -/
def LIx.toR (Pc priv thD : Finset 𝔸) : LIx 𝔸 → RIx 𝔸
  | .src (.thr t) => .lib (.thr t)
  | .src .rest => .srest
  | .src (.lock ℓ) => if ℓ ∈ Pc then .lib (.lock ℓ) else .tgt (.lock ℓ)
  | .src (.ent a) => if a ∈ Pc then .lib (.ent a) else .tgt (.ent a)
  | .src i => .tgt i
  | .old .rest => .orest
  | .old i => .lib i
  | .rst .rest => .r0
  | .rst (.ent a) => if a ∈ priv ∨ a ∈ thD then .tgt (.ent a) else .ph a
  | .rst i => .tgt i

/-- Where a part of the target is on the source side.  `oD`: the ids of the old threads; `RD`: the names
of the threads of the own table; `rl`: the locks of the own table that are read. -/
def RIx.toL (Pc priv oD RD thD : Finset 𝔸) (rl : 𝔸 → Prop) [DecidablePred rl] : RIx 𝔸 → LIx 𝔸
  | .lib (.thr t) => if t ∈ oD then .old (.thr t) else .src (.thr t)
  | .lib (.lock ℓ) => if ℓ ∈ Pc then .src (.lock ℓ) else .old (.lock ℓ)
  | .lib (.ent a) => if a ∈ Pc then .src (.ent a) else .old (.ent a)
  | .lib i => .old i
  | .tgt (.lock ℓ) => if rl ℓ then .rst (.lock ℓ) else .src (.lock ℓ)
  | .tgt (.ent a) => if a ∈ RD ∧ (a ∈ priv ∨ a ∈ thD) then .rst (.ent a) else .src (.ent a)
  | .tgt i => .rst i
  | .ph a => .rst (.ent a)
  | .r0 => .rst .rest
  | .orest => .old .rest
  | .srest => .src .rest

end SSA.V4648594c.SC.Pool
