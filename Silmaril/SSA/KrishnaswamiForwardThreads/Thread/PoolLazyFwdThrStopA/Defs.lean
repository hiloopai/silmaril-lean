module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V96c4f21a.SC.Pool (FwdAt FwdMoveTo)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

/-- **A case of a `stop` of a thread of the rest that the rest did not fork**: the statement of
`FwdThrStopOk` after the real move is read (the thread `s`, its tree, part and run token), with the id
`θ s` not of `priv`, and the condition `C` on the state of the rest layer, the lazy pool, the id and
the part of the lazy thread. -/
def FtsSub (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (C : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) → Cfg 𝔸 S W Fml Z → 𝔸 → Part 𝔸 W Fml → Prop) :
    Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr)
    (ρ ρ' : Cfg 𝔸 S W Fml Y) (ga ga' : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q)
    (z : Part 𝔸 W Fml) (acc : Bool) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z) (s : 𝔸)
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
    (p : Part 𝔸 W Fml) (Q : Fml),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x) →
    FitsAt sem σr ga z →
    BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.stop s p)) (ρ', ga', o) →
    (acc = true → F o.env) →
    Move sem σr ga (.node (.stop s p)) σr' ga' → Fits sem σr' ga' →
    ρ'.out = FMap.empty → ρ'.pool ≠ FMap.empty → σr'.out = FMap.empty →
    ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) → ρ.tok.val s = some Q →
    p ∈ sem Q → θ s ∉ x.priv → C x σl (θ s) (((bdPerm pre)⁻¹ * θ) • p) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o))
      (Dl, σl, Sum.inl x)

/-- The label `stop t p` names no stand-in that is not bound, and none of the liberal environment that
is not made. -/
def FtsCleanN {Q₀ : Type u} (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)) (t : 𝔸)
    (p : Part 𝔸 W Fml) : Prop :=
  Disjoint (Lbl.stop t p : SSA.Pool.Lbl 𝔸 W Fml).names (x.wait ∪ x.env.free)

/-- The part has no cell of a private copy of a lock that is free in the own table. -/
def FtsCleanC {Q₀ : Type u} (x : LzSt 𝔸 S W Fml Y Q₀) (p : Part 𝔸 W Fml) : Prop :=
  ∀ ℓ ∈ p.2.2.1.dom, ℓ ∈ x.priv ∨ ∀ (R : Fml) (r : Part 𝔸 W Fml), x.pool.lk.val ℓ ≠ some (R, .free r)

/-- **`LzThr.out`, the lazy pool with no entry of the thread** (`EAct.gone` on both sides).  Proved:
`ftsOutGoneOk` (`PoolLazyFwdThrStopB.lean`). -/
def FtsOutGoneOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtsSub M sem E fz own G Rs F τz d Jr fun x σl t p =>
    FtsCleanN x t p ∧ Disjoint (tkn p) x.priv ∧ σl.th.val t = none

/-- **`LzThr.out`, the lazy pool with an entry of the thread** (`EAct.stop` on both sides).  Proved:
`ftsOutStopOk` (`PoolLazyFwdThrStopB.lean`). -/
def FtsOutStopOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtsSub M sem E fz own G Rs F τz d Jr fun x σl t p =>
    FtsCleanN x t p ∧ Disjoint (tkn p) x.priv ∧ FtsCleanC x p ∧ σl.th.val t ≠ none

/-- **`LzThr.own` with `deferStop`**: the label names a stand-in.  Proved: `ftsDeferOk`
(`PoolLazyFwdThrStopB.lean`). -/
def FtsDeferOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtsSub M sem E fz own G Rs F τz d Jr fun x _ t p => ¬ FtsCleanN x t p

/-- A clean stop outside the private names that fails the token or cell condition. -/
def FtsGapOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtsSub M sem E fz own G Rs F τz d Jr fun x σl t p =>
    FtsCleanN x t p ∧ ¬ (Disjoint (tkn p) x.priv ∧ (σl.th.val t = none ∨ FtsCleanC x p))

end

end SSA.V13afee2b.SC.Pool
