module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestA.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnvQ.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERestB.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The product after a move of `E` beside a pool. -/
theorem fee_bsEnv_prod {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    BigJoin (x'.1.part (E.part x'.2.2)) x'.1.slots x'.2.1 :=
  proof_fee_bsEnv_prod h

/-- **A move of `E` beside the old threads, before the result of the round is taken**, at any
label. -/
theorem fee_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb l₀)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N l₀ acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) :
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
  proof_fee_start E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hbs hfree hpriv hMv hF hB hgv hstart

end SSA.Vf0941925.SC.Pool
