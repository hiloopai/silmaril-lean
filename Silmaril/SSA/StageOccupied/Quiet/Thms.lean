module

public import Silmaril.SSA.StageOccupied.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERest.Defs
import Silmaril.Proofs.SSA.StageOccupied.Quiet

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

open SSA.V96c4f21a.SC.Pool (NoExp)

/-- Quiet lower moves with an occupied rest may change the product heap.
Adapted from Neel Krishnaswami’s proof of `fee_after_keep` at f590ad4c.
We use the fit after the real move to construct a new lazy product. -/
theorem quietEdge (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N .quiet acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hne : q.1.pool ≠ FMap.empty) :
    ∃ (θ' : FinPerm 𝔸) (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc l' ∧
      (∀ a ∈ D, θ' a = θ a) ∧
      l'.2.1 = l.2.1 ∧ x'.pool = x.pool ∧ x'.wait = x.wait ∧ x'.priv = x.priv ∧
      x'.park = x.park ∧ x'.env.free = x.env.free ∧ x'.prod.2 = x.prod.2 ∧
      (NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x →
        NoExp sem l'.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x'.env) x') ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l' :=
  Proofs.quietEdge E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hl hm hbs hfree hpriv hMv hF hB hne

theorem afterQuiet (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N .quiet acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hne : q.1.pool ≠ FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
  Proofs.afterQuiet E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hl hm hbs hfree hpriv hMv hF hB hne

/-- Krishnaswami's exact changed-product proposition at f590ad4c. -/
theorem feeAfterQuietOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    SSA.Vf590ad4c.SC.Pool.FeeAfterQuietOk M sem E fz own G Rs F τz d Jr :=
  Proofs.feeAfterQuietOk E fz own G Rs F τz d Jr

end SSA.Pool.StageOccupied
