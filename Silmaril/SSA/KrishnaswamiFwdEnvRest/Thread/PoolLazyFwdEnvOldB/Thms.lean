module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOldB.lean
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

/-- **A step of an old thread beside the lazy rest, at a start state**: the lazy environment moves to
the start state over the state after. -/
theorem feo_lazy_move_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hlz : LRel NoRes lz l₀) (hlb : SSA.SC.Pool.LbThr M sem E e B N l₀ e') (hacc : acc = true → F e.env)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part e) l₀ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hN : N ⊆ sn ∪ B ∪ lz.names)
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hmv : Move sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) lz σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ N ∪ supp (𝔸 := 𝔸) zl.1, σ',
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ lz.names))) :=
  proof_feo_lazy_move_start hlz hlb hacc hok hN hfit hmv hfit' hd

/-- **A step of an old thread that makes no stand-in, before the result of the round is taken.** -/
theorem feo_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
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
    (hq1 : q'.1 = q.1) (hlb : SSA.SC.Pool.LbThr M sem E q.2.2 B N l₀ q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) (hfr : q'.2.2.free = q.2.2.free) :
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
  proof_feo_start E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq1 hlb hacc hMv hF hB hgv hstart hfr

end SSA.Vf0941925.SC.Pool
