module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Local

/-! Local table fragment of Neel Krishnaswami's split transitions. -/

public section

universe u

namespace SSA.Pool.StageOccupied

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

theorem noOld {o o' : LibSt 𝔸 S W Fml Y E.Q} {t : MvLbl 𝔸 W Fml Y}
    (idle : o.pool.pool = FMap.empty) (old : SSA.SC.Pool.LbThr M sem E o B N t o') : False :=
  Proofs.noOld idle old

/-- The copy and payload guards for these moves are automatic. -/
theorem move (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (no : NoNode E) (inside : Inside (E := E) x)
    (locality : LocalTarget θ l.2.1 lb)
    (hf : FitsAt sem σ q.2.1 z) (obs : (Env.goOn M sem E F d).move q B N lb acc q')
    (mv : Move sem σ q.2.1 lb σ' q'.2.1) (fit : Fits sem σ' q'.2.1)
    (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (good : ∀ s y p, σ.out.val s = some (y, p) → Jr y p)
    (out : q'.1.out = FMap.empty) (keep : q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty)
    (after : q'.1.pool ≠ FMap.empty → σ'.out = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l :=
  Proofs.move H h no inside locality hf obs mv fit fresh good out keep after

end SSA.Pool.StageOccupied
