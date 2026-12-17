module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyFwd.Shared.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision 85664de666a61232c550a7f2165b318791325720. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V85664de6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (FwdAt CopyKept FwdStepOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **What a move of the real environment has on the lazy side**: the lazy environment has a move
with the same mark, and after it moves that are not marked (the second half of a binding, and the
private copies that can be put), to a state of the rest layer in the relation with the real state
after, at a renaming that agrees with the one before on the names `D` known before. -/
def FwdMoveTo (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (θ : FinPerm 𝔸) (D : Finset 𝔸)
    (acc : Bool) (r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
    Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
    (∀ a ∈ D, θ' a = θ a) ∧
    FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l'

/-- **What is to be shown of a move of the real environment that goes on** (a step of a thread of the
rest, the move in which the rest goes on from the result of the round, a step of an old thread, a move
of `E`): `FwdMoveTo`.  The move is taken apart (the fields of `EMove`: the names known `D`, the two
pools, the two states of the environment, the names `B` and `N`, the label `lb`, the witness `z` of
the fit), since the two hypotheses on it are at its label, and two states do not fix the label of a
move between them.  If the move is, at `lb`, a move of the liberal environment with the pool of the
rest beside it (`BsEnv`: a move of `E`, a step of an old thread, the take of a result of the rest),
it leaves the real table as it is at the private copies that are read (`CopyKept`).  If it is, at
`lb`, a step of a thread of the rest or the `cont` (`RsThr`): what the thread is given by a take that
the own table does not answer (`TakesOut`: the result that it goes on from, the part of an entry of
the table of the pool) names no stand-in of the liberal environment that is not made, the label being
read at the type `Z` of the lazy side (of a result that goes on only what `τz` shows is given: the
half that it drops may name such a stand-in, and the lazy rest then names it too).  Both are given by
(S4) (`FwdRunOk`, `PoolLazyS4.lean`).  The results of the real pool are good; the real rest has no
result after the move (the thread of the loop stays in the pool); and once the result of the round is
taken the real pool has no result after the move.  A proposition: it is not proved; it follows from
its three cases (`FwdMoveEnvOk`, `FwdMoveThrOk`, `FwdMoveContOk`). -/
def FwdMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F d).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' → CopyKept θ pre x σr σr') →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of a move of the liberal environment with the pool of the rest beside
it** (`BsEnv`: a move of `E`, a step of an old thread, the take of a result of the rest).  `CopyKept`
is a hypothesis.  A proposition: it is not proved. -/
def FwdMoveEnvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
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
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of a step of a thread of the rest** (`BsThr`, at a label that is no
`cont`).  What the thread is given by a take that the own table does not answer names no stand-in of
the liberal environment that is not made.  A proposition: it is not proved. -/
def FwdMoveThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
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
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of the move in which the rest goes on from the result of the round**
(`RsThr.resume`: the label is a `cont`, and the result `zz` goes on as the thread `d zz` of the pool
of the rest).  The result, read at the type `Z`, with its part, the id of its thread and its run
token, names no stand-in of the liberal environment that is not made.  A proposition: it is not
proved. -/
def FwdMoveContOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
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
    q'.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end

end SSA.V85664de6.SC.Pool
