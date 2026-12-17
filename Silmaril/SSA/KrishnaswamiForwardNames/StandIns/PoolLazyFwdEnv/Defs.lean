module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdEnvQ.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnv.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V96c4f21a.SC.Pool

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

/-- **The case of a step of an old thread** (`BsEnv.env` over `LbThr`): the pool of the rest stays,
and the move of the liberal environment is a step of an old thread (`LbThr.out`, `LbThr.own`).  Not
proved.  (With the first form of `FwdAt.names` it was false at `BStep.base` with a loose `N`; with `names` on a
support of the real state it is no longer refuted by that run.) -/
def FwdEnvOldOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    q'.1 = q.1 → SSA.SC.Pool.LbThr M sem E q.2.2 B N l₀ q'.2.2 → (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of a move of `E` beside the old threads** (`BsEnv.env` over `BsEnv` of `E`: a move of
`E`, or the take of a result of an old thread): the pool of the rest stays.  Not proved.  Its `N` is
`B` (`FwdHyp.tight`), so the obstacle of `FwdEnvOldOk` is not met at a move of `E`; at the take of a
result of an old thread (`BsEnv.take` of `E` beside the old threads) the label of the move of `E` is
a `cont` and its `N` is `B` too. -/
def FwdEnvEOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    q'.1 = q.1 →
    BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N l₀ acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env) →
    q'.2.2.free = q.2.2.free → q'.2.2.priv = q.2.2.priv →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **What is left of `FwdEnvEOk`**: all but a quiet move of `E` (not a take) before the result of
the round is taken, which is `fwdEnv_E_quiet_start` (`PoolLazyFwdEnvQ.lean`).  A proposition: it is
not proved. -/
def FwdEnvERestOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    q'.1 = q.1 →
    BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N l₀ acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env) →
    q'.2.2.free = q.2.2.free → q'.2.2.priv = q.2.2.priv →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    ¬ (l₀ = .quiet ∧ q.1.pool = FMap.empty ∧ q'.2.2.pool = q.2.2.pool) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end SSA.V96c4f21a.SC.Pool
