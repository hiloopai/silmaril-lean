module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOld.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

/-! The objections in these docstrings are Krishnaswami’s manuscript arguments.
The propositions record obligations. See `docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md`. -/

@[expose] public section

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

/-- **The case of `FwdEnvOldOk` of a step that makes a stand-in of the liberal environment that is
not made** (`LbThr` with `B ∩ free ≠ ∅`: the state after has fewer stand-ins).  Not proved.
**False as `FwdAt` stands.**  A run: before the result of the round is taken (`θ = 1`, `pre = []`,
the lazy state `LzSt.start (lib.part o) o sn`, the real rest `cfg0`), `o.free = {v}`, and the pool of
the round has a thread with the id `v` (with no run token).  No clause of `FwdAt` forbids it: `libFree`
is on the old threads and `E` only, `tkFree` on the tokens only, and `PreStart.conf` is read at
`o.noFree`.  An old thread at `fork` forks, in its own table (`LbThr.own`, `Step.fork`), the child `v`:
`v` leaves `free`, the real move makes no name (`B \ V = ∅`), its label is `quiet`, the pool of the
round stays, the part shown keeps its tokens (the tokens at `v` are stripped, `v ∈ priv`), so `Fits`
after holds; `CopyKept` and the hypothesis on `given` are trivial.  After the move, at any renaming
`θ'`, the old threads (`θ' • o'`, `FwdAt.env`) and the lazy pool of the round (`RoundPool`) both have
a thread `θ' v`, so `PreStart.libThr` (before) and `BackInv.libThr` (after) both fail: no state is in
the relation after.  The same run with `newlock` breaks `PreStart.oldTok`/`BackInv.libPrivApart`.  The
missing clause: no id of a thread, a run token, a result or an entry of the pool of the round is a
stand-in of `x.env.free`. -/
def FwdEnvOldMakeOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    q'.1 = q.1 → SSA.SC.Pool.LbThr M sem E q.2.2 B N l₀ q'.2.2 → (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    q'.2.2.free ≠ q.2.2.free →
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdEnvOldOk` after the result of the round is taken, of a step that makes no
stand-in.**  Not proved.  What it needs, beyond what `feo_start` uses: (i) the lazy product after the
move (`BsEnv.env` asks a `BigJoin` of the parts of the lazy rest with the part of the liberal
environment after) and the lazy pool fitting after (`EMove`): a transfer of the real `Fits` after to
the lazy side, from `FwdHeapInv` read at a frame (the part of the liberal environment changes, by an
action of the model, with a frame that `BStep.base` does not fix); no such lemma is in Lean; (ii) a
binding first (`LzBd`) when the label, renamed, gives a name of `pre.map Prod.snd`; (iii) at a node on
an entry that the rest made (`x.priv`) the lazy table of the pool has no entry: an invariant that the
part of the liberal environment has no token of `x.priv` is not among the clauses. -/
def FwdEnvOldAfterOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    q'.1 = q.1 → SSA.SC.Pool.LbThr M sem E q.2.2 B N l₀ q'.2.2 → (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    q.1.pool ≠ FMap.empty → q'.2.2.free = q.2.2.free →
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end SSA.Vf0941925.SC.Pool
