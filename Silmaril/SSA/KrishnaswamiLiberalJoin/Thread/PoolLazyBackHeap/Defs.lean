module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackHeap.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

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

end

end SSA.V6807f849.SC.Pool
