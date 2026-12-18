module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThr.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.SC.Pool (LibSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The case of `FwdMoveThrOk` at the labels of the real step that have the property `P`**: the
statement of `FwdMoveThrOk` with the hypothesis `P lb`. -/
def FwdThrAtOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (P : MvLbl 𝔸 W Fml Zr → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    P lb →
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- Quiet rest-thread move. See `fwdThrBaseOk`. -/
def FwdThrBaseOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => lb = .quiet

/-- Fork by a thread of the rest. See `fwdThrForkOk`. -/
def FwdThrForkOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a Q, lb = .node (.fork a Q)

/-- Lock creation by a thread of the rest. See `fwdThrNewlockOk`. -/
def FwdThrNewlockOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ R r, lb = .node (.newlock ℓ R r)

/-- **`stop` by a thread of the rest** (`BStep.stop`, `BStep.stopRest`).  Lazy move planned:
`LzThr.own` (plain) for a thread that the rest forked; for a thread with an entry that is no copy,
`LzThr.out` if the part is clean, `LzThr.own` with `deferStop` if not.  **Proved but one case**:
`fwdThrStopOk` (`PoolLazyFwdThrStop.lean`), from the proposition `FtsGapOk` (a label that names no
stand-in with a part that cannot be put), which is not proved. -/
def FwdThrStopOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a p, lb = .node (.stop a p)

/-- **`join` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain) on an entry of `priv`
or on a private copy; `LzThr.out` with the bindings of the names that the part taken gives, on an
entry that is no copy.  **Proved in the own table**: `fwdThrJoinOk` (`PoolLazyFwdThrJoin.lean`),
from the propositions `FtjOutOk` and `FtjBindOk` (the table of the pool), which are not proved. -/
def FwdThrJoinOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a p, lb = .node (.join a p)

/-- **`detach` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain, or `detach` on a
private copy), or `LzThr.out`.  **Proved**: `fwdThrDetachOk` (`PoolLazyFwdThrDetach.lean`). -/
def FwdThrDetachOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a, lb = .node (.detach a)

/-- **`acquire` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain) on an entry of
`priv` or a private copy; `LzThr.out` after the bindings of the names that the part gives, on an
entry that is no copy (a name of `x.env.free` in the part is excluded by the hypothesis on
`TakesOut`).  **Proved at an entry that the rest made**: `fwdThrAcquireOk`
(`PoolLazyFwdThrAcq.lean`), from the propositions `FtaCopyOk`, `FtaOutOk`, `FtaBindOk`, which are not
proved. -/
def FwdThrAcquireOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.acquire ℓ r)

/-- **`release` by a thread of the rest.**  Lazy move planned: `LzThr.out` (a clean part, no copy);
`LzThr.own` (plain) then the flush `LzPub.rel` (a clean part, a copy that the rest holds);
`LzThr.own` with `deferRel` or plain (a part that is not clean).  **Proved at an entry that the rest
made and when deferred**: `fwdThrReleaseOk` (`PoolLazyFwdThrRel.lean`), from the propositions
`FtrCopyDirtyOk`, `FtrOutOk`, `FtrFlushOk`, `FtrPrivTkOk`, which are not proved. -/
def FwdThrReleaseOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.release ℓ r)

/-- **`destroy` by a thread of the rest.**  Lazy move planned: `LzThr.own` with `destroy` on a
private copy (the cell is parked), plain on an entry of `priv`; `LzThr.out` after the bindings on
an entry that is no copy.  **Proved in the own table**: `fwdThrDestroyOk`
(`PoolLazyFwdThrDes.lean`), from the propositions `FtyOutOk` and `FtyBindOk` (the table of the pool),
which are not proved. -/
def FwdThrDestroyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.destroy ℓ r)

end

end SSA.V3d458426.SC.Pool
