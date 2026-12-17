module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdHeapInvA.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

public section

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

variable {Q : Type u} [MulAction (FinPerm 𝔸) Q]

/-- **The accounting, at a slot of the table of the lazy pool.** -/
theorem fhi_tblL {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {ga gs : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom))
    (cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held))
    (deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧ ∃ R, σl.lk.val ℓ = some (R, .held))
    (cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)))
    (deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧ ∃ Q, σl.th.val a = some (Q, .running))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {T : Finset (FRx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ T)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFlt : ∀ i, Fl (.tbl i) = (σl.part gs i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkA : k ∉ A) (hke : k ≠ .env) (hks : k ∈ σl.slots)
    (hkt : slotTblEnv k = true) :
    Fl (.tbl k) = emp ∨ (FLx.toR x.priv σl.th.dom (.tbl k) ∈ T ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom (.tbl k)) = .tbl k ∧
      Fr (FLx.toR x.priv σl.th.dom (.tbl k)) = Fl (.tbl k)) :=
  proof_fhi_tblL hTbl privApart cpLk deadLk cpTh deadTh hlk hth mem_tbl hFrt hFlt rl hrl k hkA hke hks hkt

/-- **The accounting, at a slot of the pool of the lazy rest, renamed.** -/
theorem fhi_rstL {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL ga gs : Part 𝔸 W Fml}
    (hPool : BackPool ρ σl x ρa) (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom))
    (cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held))
    (cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {T : Finset (FRx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (hAg : ∀ i ∈ A, σa.part ga i = σl.part gs i)
    (mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ T)
    (mem_rho : Slot.env ∉ A → ∀ k, k ≠ .rest → k ∈ ρa.slots → FRx.rho k ∈ T)
    (mem_r0 : Slot.env ∉ A → FRx.r0 ∈ T)
    (mem_ph : Slot.env ∉ A → ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.th.dom → FRx.ph a ∈ T)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFrho : ∀ i, Fr (.rho i) = (ρa.part gL i).1)
    (hFr0 : Fr .r0 = ((ρ • x.pool).part gL .rest).1)
    (hFph : ∀ a, Fr (.ph a) = ((ρ • x.pool).part gL (.ent a)).1)
    (hFlr : ∀ i, Fl (.rst i) = ((ρ • x.pool).part gL i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hk : k ∈ (ρ • x.pool).slots)
    (hkeep : Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) :
    Fl (.rst k) = emp ∨ (FLx.toR x.priv σl.th.dom (.rst k) ∈ T ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom (.rst k)) = .rst k ∧
      Fr (FLx.toR x.priv σl.th.dom (.rst k)) = Fl (.rst k)) :=
  proof_fhi_rstL hPool hTbl privApart cpLk cpTh hlk hth hAg mem_tbl mem_rho mem_r0 mem_ph hFrt hFrho hFr0 hFph hFlr rl hrl k hk hkeep

/-- **The accounting, at a slot of the real table.** -/
theorem fhi_tblR {σl : Cfg 𝔸 S W Fml Z} {σa : Cfg 𝔸 S W Fml Zr} {ρa : Cfg 𝔸 S W Fml Y}
    {x : LzSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL ga gs : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ ∅ σl x (ρa.withTbl σa.toTbl))
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {A : Finset (Slot 𝔸)} {Sx : Finset (FLx 𝔸)} {Fr : FRx 𝔸 → W} {Fl : FLx 𝔸 → W}
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (mem_tblL : ∀ k, k ∉ A → k ≠ .env → k ∈ σl.slots → slotTblEnv k = true → FLx.tbl k ∈ Sx)
    (mem_rst : ∀ k ∈ (ρ • x.pool).slots, (Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) →
      FLx.rst k ∈ Sx)
    (hFrt : ∀ i, Fr (.tbl i) = (σa.part ga i).1) (hFlt : ∀ i, Fl (.tbl i) = (σl.part gs i).1)
    (hFlr : ∀ i, Fl (.rst i) = ((ρ • x.pool).part gL i).1)
    (k : Slot 𝔸) (hkA : k ∉ A) (hke : k ≠ .env) (hks : k ∈ σa.slots)
    (hkt : slotTblEnv k = true) :
    Fr (.tbl k) = emp ∨ (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k) ∈ Sx ∧
      FLx.toR x.priv σl.th.dom (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k)) = .tbl k ∧
      Fr (.tbl k) = Fl (FRx.toL x.priv x.pool.th.dom σl.th.dom rl (.tbl k))) :=
  proof_fhi_tblR hTbl hlk hth rl hrl mem_tblL mem_rst hFrt hFlt hFlr k hkA hke hks hkt

end

end SSA.V30ccd958.SC.Pool
