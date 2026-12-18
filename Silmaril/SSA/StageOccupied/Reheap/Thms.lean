module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Reheap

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

/-- Replace the lower observer heap while retaining the token component.
Only the owned names of the frame of the lazy rest must be fixed by
the pending bindings. This follows at the source, before the heap changes. -/
theorem replaceHeap {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {fz : Z → Y} {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {τz : Zr → Z}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σa : Cfg 𝔸 S W Fml Zr} {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y}
    {lib lib' ext ga : Part 𝔸 W Fml}
    (h : BackHyp M sem E fz own G) (round : RoundPool τz σa σl) (hp : Proph pre x)
    (pool : BackPool (bdPerm pre) σl x ρa)
    (tbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl))
    (nil : ρa.toTbl = Tbl.nil)
    (inv : BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) lib ext)
    (fitL : Fits sem σl (LzSt.shown x))
    (prodR : BigJoin (ρa.part lib') ρa.slots ga) (fitR : Fits sem σa ga)
    (tok : lib'.2 = lib.2) :
    ∃ u : W, BigJoin (x.pool.part lib') x.pool.slots (u, x.prod.2) ∧
      Fits sem σl (u, (LzSt.shown x).2) :=
  Proofs.replaceHeap h round hp pool tbl nil inv fitL prodR fitR tok

end SSA.Pool.StageOccupied
