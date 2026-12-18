module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThr.lean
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

/-- **A quiet step of a thread of the rest: an action of the model** (`BStep.base`; a `ret` is
excluded by `q'.1.out = ∅`, `fwdThr_quiet_base`).  Lazy move planned: `LzThr.out` (base), with the
least `N`.  **Proved**: `fwdThrBaseOk` (`PoolLazyFwdThrBase.lean`).

**It was not provable from the first `FwdAt`**, for the reason of `FwdThrForkOk`: a name that the action
makes may be a name of `G` that the real side does not know.  (Against the form of `FwdAt.names` before
its repair, `∀ a ∈ r.1, θ a ∈ l.1`, the case was false outright: `BStep.base` bounds the names `N`
that the thread learns only from below, the real side then knows any names, and the lazy side knows
only names that it has seen.  The repair of `names` to a support of the real state removes that.) -/
def FwdThrBaseOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => lb = .quiet

/-- **`fork` by a thread of the rest** (`BStep.fork`).  Lazy move planned: `LzThr.own` (plain), the
entry is of the own table and `priv` grows.

**Was not provable from `FwdAt` as first stated; the clause asked for below is in `FwdAt` since
(`FwdAt.gKnown`, and `names` on a support).  Proved: `fwdThrForkOk` (`PoolLazyFwdThrFork.lean`); the
heaps of the two sides are not used (a move by `LzThr.own` keeps the part shown).**  The first
finding, kept as it was written:  The id `a` of the child is a name that the step makes:
`a ∉ D` (known before).  `FwdAt` has no clause that the names had for good are known on the real
side (`G ⊆ r.1`).  If `a ∈ G \ D`, `θ'` fixes `a` (`fixG`) and `bdPerm pre` fixes it (a name of `G` is
seen, `BackInv.seenG`, so no name bound later, and no stand-in), so the lazy child has the id `a`,
which the lazy side knows (`G ⊆ x.seen ⊆ l.1`): the lazy step cannot make it.  **Repair**: a clause
`G ⊆ r.1` of `FwdAt` (it holds at the first state, where the names known are those of the lazy side
and `PreStart.seen` has `G ⊆ sn ⊆ D`, and the names known only grow).  The label of `BStep.fork`
fixes `N = B = {a}`, so the case has not the defect of `FwdThrBaseOk`. -/
def FwdThrForkOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a Q, lb = .node (.fork a Q)

/-- **`newlock` by a thread of the rest** (`BStep.node` with `NodeOf.newlock`).  Lazy move planned:
`LzThr.own` (plain), the entry is of the own table and `priv` grows.

**Not provable from `FwdAt` as stated**, for the reason of `FwdThrForkOk`: the lock made may be a
name of `G` that the real side does not know. -/
def FwdThrNewlockOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ R r, lb = .node (.newlock ℓ R r)

/-- **`stop` by a thread of the rest** (`BStep.stop`, `BStep.stopRest`).  Lazy move planned:
`LzThr.own` (plain) for a thread that the rest forked; for a thread with an entry that is no copy,
`LzThr.out` if the part is clean, `LzThr.own` with `deferStop` if not.  Not proved. -/
def FwdThrStopOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a p, lb = .node (.stop a p)

/-- **`join` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain) on an entry of `priv`
or on a private copy; `LzThr.out` with the bindings of the names that the part taken gives, on an
entry that is no copy.  Not proved. -/
def FwdThrJoinOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a p, lb = .node (.join a p)

/-- **`detach` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain, or `detach` on a
private copy), or `LzThr.out`.  Not proved. -/
def FwdThrDetachOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ a, lb = .node (.detach a)

/-- **`acquire` by a thread of the rest.**  Lazy move planned: `LzThr.own` (plain) on an entry of
`priv` or a private copy; `LzThr.out` after the bindings of the names that the part gives, on an
entry that is no copy (a name of `x.env.free` in the part is excluded by the hypothesis on
`TakesOut`).  Not proved. -/
def FwdThrAcquireOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.acquire ℓ r)

/-- **`release` by a thread of the rest.**  Lazy move planned: `LzThr.out` (a clean part, no copy);
`LzThr.own` (plain) then the flush `LzPub.rel` (a clean part, a copy that the rest holds);
`LzThr.own` with `deferRel` or plain (a part that is not clean).  Not proved. -/
def FwdThrReleaseOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.release ℓ r)

/-- **`destroy` by a thread of the rest.**  Lazy move planned: `LzThr.own` with `destroy` on a
private copy (the cell is parked), plain on an entry of `priv`; `LzThr.out` after the bindings on
an entry that is no copy.  Not proved. -/
def FwdThrDestroyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdThrAtOk M sem E fz own G Rs F τz d Jr fun lb => ∃ ℓ r, lb = .node (.destroy ℓ r)

end SSA.V96c4f21a.SC.Pool
