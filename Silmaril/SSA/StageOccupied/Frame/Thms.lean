module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Frame

/-! Independent extension of Neel Krishnaswami's *ssa-v2*, §4.15. -/

public section
universe u
namespace SSA.Pool.StageOccupied
open Nom SepAlg
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open SSA.V15c66f83.SC.Pool
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdAt FwdAtW FwdMoveTo)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- Compare the heaps after removing the lower observer. The real frame
equals the join of the lazy round frame and the renamed lazy rest frame.
Adapted from Neel Krishnaswami’s proof of `fwdHeapInv` at 30ccd958.
Here the round includes its thread slots and both lower observer heaps
are empty. No separation-algebra cancellation is needed. -/
theorem frameSplit {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {τz : Zr → Z}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {σa : Cfg 𝔸 S W Fml Zr} {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y}
    {lib ext ga gs ar al rr rlz : Part 𝔸 W Fml} {w : W}
    (round : RoundPool τz σa σl) (hP : Proph pre x)
    (hPool : BackPool (bdPerm pre) σl x ρa)
    (hTbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl))
    (hnil : ρa.toTbl = Tbl.nil)
    (hInv : BackInv (Q := Q) sem own G gh D σl (LzSt.noFree x) lib ext)
    (rt : BigJoin (σa.part ga) (σa.slots.erase .env) ar)
    (lt : BigJoin (σl.part gs) (σl.slots.erase .env) al)
    (hga : BigJoin (ρa.part emp) ρa.slots rr)
    (hlz : BigJoin (x.pool.part emp) x.pool.slots rlz)
    (total : Join ar.1 rr.1 w) :
    Join al.1 (bdPerm pre • rlz.1) w :=
  Proofs.frameSplit round hP hPool hTbl hnil hInv rt lt hga hlz total

end SSA.Pool.StageOccupied
