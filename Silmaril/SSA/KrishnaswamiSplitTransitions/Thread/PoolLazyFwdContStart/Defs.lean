module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdContStart.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContStart.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V4e6bef02.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The case of `FwdMoveContOk` at the first disjunct of `FwdAtW.phase`**: the pool of the real rest
has no thread, the lazy state is a start state whose part is the part of the liberal environment, with
`PreStart`. -/
def FwdContStartOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (s : 𝔸) (zz : Zr) (rp : Part 𝔸 W Fml) (ot : Option Fml) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    (q.1.pool = FMap.empty ∧
      ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
        g = (SSA.SC.Pool.Env.liberal M sem E F).part x.env ∧
        PreStart M sem E G Rs F l.1 l.2.1 g (LibSt.noFree x.env) sn) →
    FitsAt sem σr q.2.1 z →
    RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d q B N (.cont s zz rp ot) q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.cont s zz rp ot) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        TakesOut pre x (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end

end SSA.Vf590ad4c.SC.Pool
