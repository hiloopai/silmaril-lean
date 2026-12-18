module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Family

/-! Independent extension of Neel Krishnaswami’s split move cases. -/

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

open SSA.Ve4af7af9.SC.Pool (TakesOut)

/-- At a local target, the split payload guard for the rest is
automatic even in the presence of unmade liberal names. -/
theorem not_outside (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) (scope : LocalTarget θ l.2.1 lb)
    (mv : Move sem σ q.2.1 lb σ' q'.2.1) : ¬ TakesOut pre x (θ • lb) :=
  Proofs.not_outside h occ scope mv

/-- Match any of the nine rest-thread move kinds at a local target. -/
theorem restMove (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) (scope : LocalTarget θ l.2.1 lb)
    {l₀ : MvLbl 𝔸 W Fml Y} (rel : LRel NoRes lb l₀)
    (work : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q')
    (mark : acc = true → F q.2.2.env)
    (hf : FitsAt sem σ q.2.1 z) (mv : Move sem σ q.2.1 lb σ' q'.2.1)
    (fit : Fits sem σ' q'.2.1) (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (stop : ∀ a p, lb = .node (.stop a p) → θ a ∈ x.priv)
    (out : q'.1.out = FMap.empty) (stay : q'.1.pool ≠ FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l :=
  Proofs.restMove H h occ scope rel work mark hf mv fit fresh stop out stay

end SSA.Pool.StageOccupied
