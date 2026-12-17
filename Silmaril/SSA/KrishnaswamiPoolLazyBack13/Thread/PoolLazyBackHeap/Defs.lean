module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackHeap.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-! ## Indices of the accounting -/

/-- The places of the parts of the source side: a slot of the pool, of the old threads, of the rest
renamed. -/
inductive LIx (𝔸 : Type u) : Type u
  | src (i : Slot 𝔸)
  | old (i : Slot 𝔸)
  | rst (i : Slot 𝔸)
  deriving DecidableEq

/-- The places of the parts of the target: a slot of its pool, of its liberal environment, a phantom, and
the three pieces of the two rest slots. -/
inductive RIx (𝔸 : Type u) : Type u
  | tgt (i : Slot 𝔸)
  | lib (i : Slot 𝔸)
  | ph (a : 𝔸)
  | r0
  | orest
  | srest
  deriving DecidableEq

/-- The family on the source side. -/
def LIx.fam {L : Type*} (fs fo fr : Slot 𝔸 → L) : LIx 𝔸 → L
  | .src i => fs i
  | .old i => fo i
  | .rst i => fr i

/-- The family on the target. -/
def RIx.fam {L : Type*} (ft fl : Slot 𝔸 → L) (fp : 𝔸 → L) (u v w : L) : RIx 𝔸 → L
  | .tgt i => ft i
  | .lib i => fl i
  | .ph a => fp a
  | .r0 => u
  | .orest => v
  | .srest => w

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

end SSA.V35c1ddb8.SC.Pool
