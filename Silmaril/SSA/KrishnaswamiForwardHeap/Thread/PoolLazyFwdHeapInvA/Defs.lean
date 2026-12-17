module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwd.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdHeapInvA.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr]

/-- The places of the parts of the lazy side: a slot of the table of the lazy pool (or its part
shown), a slot of the pool of the lazy rest, renamed. -/
inductive FLx (𝔸 : Type u) : Type u
  | tbl (i : Slot 𝔸)
  | rst (i : Slot 𝔸)
  deriving DecidableEq

/-- The places of the parts of the real side: a slot of the real table, a slot of the real rest, the
piece `r₀` of its rest slot, a phantom. -/
inductive FRx (𝔸 : Type u) : Type u
  | tbl (i : Slot 𝔸)
  | rho (i : Slot 𝔸)
  | r0
  | ph (a : 𝔸)
  deriving DecidableEq

/-- The family on the lazy side. -/
def FLx.fam {L : Type*} (ft fr : Slot 𝔸 → L) : FLx 𝔸 → L
  | .tbl i => ft i
  | .rst i => fr i

/-- The family on the real side. -/
def FRx.fam {L : Type*} (ft fr : Slot 𝔸 → L) (u : L) (fp : 𝔸 → L) : FRx 𝔸 → L
  | .tbl i => ft i
  | .rho i => fr i
  | .r0 => u
  | .ph a => fp a

/-- Where a part of the lazy side is on the real side.  `priv`: the entries that the rest made; `thD`:
the threads of the table of the lazy pool. -/
def FLx.toR (priv thD : Finset 𝔸) : FLx 𝔸 → FRx 𝔸
  | .tbl i => .tbl i
  | .rst (.lock ℓ) => .tbl (.lock ℓ)
  | .rst (.ent a) => if a ∈ priv ∨ a ∈ thD then .tbl (.ent a) else .ph a
  | .rst .rest => .r0
  | .rst i => .rho i

/-- Where a part of the real side is on the lazy side.  `RD`: the threads of the own table; `rl`: the
locks of the own table that are read. -/
def FRx.toL (priv RD thD : Finset 𝔸) (rl : 𝔸 → Prop) [DecidablePred rl] : FRx 𝔸 → FLx 𝔸
  | .tbl (.lock ℓ) => if rl ℓ then .rst (.lock ℓ) else .tbl (.lock ℓ)
  | .tbl (.ent a) => if a ∈ RD ∧ (a ∈ priv ∨ a ∈ thD) then .rst (.ent a) else .tbl (.ent a)
  | .tbl i => .tbl i
  | .rho i => .rst i
  | .r0 => .rst .rest
  | .ph a => .rst (.ent a)

/-- The slots of the own table that the real table reads. -/
def FUsed (priv thD : Finset 𝔸) (rl : 𝔸 → Prop) : Slot 𝔸 → Prop
  | .lock ℓ => rl ℓ
  | .ent a => a ∈ priv ∨ a ∈ thD
  | _ => False

end

end SSA.V30ccd958.SC.Pool
