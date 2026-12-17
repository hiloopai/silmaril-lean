module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERest.lean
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

/-- **The case of `FwdEnvERestOk` after the result of the round is taken, at a quiet move of `E` that
changes the product of the state of the liberal environment** (the heap of the part of `E`; its
tokens stay).  **Not proved.**  The lazy move is the same move of the liberal environment under the
rest layer (as in `fee_after_keep`); what is missing is that the product of the parts of the lazy
rest with the new part of the liberal environment is defined (the premise `BigJoin` of `BsEnv.env`)
and that the lazy pool fits the part shown after: the real product after is defined, and the two
sides are related by the renaming `bdPerm pre` and (V) (the computation of `FwdHeapInv`, read with
the part of the liberal environment of the state after, before `FwdAt` holds there). -/
def FeeAfterQuietOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z →
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N .quiet acc q' → q'.1 = q.1 →
    BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env) →
    q'.2.2.free = q.2.2.free → q'.2.2.priv = q.2.2.priv → q'.2.2.prod ≠ q.2.2.prod →
    Move sem σr q.2.1 .quiet σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    q.1.pool ≠ FMap.empty →
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdEnvERestOk` after the result of the round is taken, at a node of `E` on the
table of the pool of the round** (`fork`, `newlock`, `acquire`, `release`, `destroy`, `join`,
`detach`, `stop`).  **Not proved, and false as stated.**

The run, with no hypothesis of the case broken.  `x.priv = {ℓ}`, the own table has `ℓ ↦ (R, held)`,
a thread `t` of the rest has a share of the cell of `ℓ` that is not held, and the part of the liberal
environment (of `E`) has the other share, held.  Nothing in `FwdAt` (nor in `BackInv`) says that the
part of the liberal environment has no token of an entry that the rest made: `cpLk`, `cpFree` speak
of the private copies only, `tsEnv` of `gh.Pc` and of the entries of the old threads, and the part
shown strips the tokens of `priv`, so `fitL` says nothing of them.  `BackTbl.lk` gives the real table
`ℓ ↦ (R, held)` (`bdPerm pre` fixes `ℓ`: `seenPriv`, `Proph`), and the real whole has the whole cell,
held.  `E` releases `ℓ` with a part `pR` of `R` from its part: a legal real move (`TAct.release` on
the real product; `MvOk` of the part of `E`; the real pool fits after: the lock is free with `pR`, the
two shares are not held).  `CopyKept` holds (`ℓ` is no copy), and the label gives nothing.  The lazy
side has no move: the move of `E` under the rest layer needs the same node on the table of the lazy
pool with the part shown, which has no entry `ℓ` (`privApart`) and no token at `ℓ`; after any lazy
move `BackTbl.lk` at `ℓ ∈ priv` asks that the own table has `ℓ ↦ (R, free pR)`, which only a step of
a thread of the rest in the own table makes, and `t` cannot release `ℓ`.

The state is not reachable: the liberal environment gets a token only from a part that the pool
gives (whose tokens agree with the table of the lazy pool, so none of `priv`), from a `stop` (stripped
of `priv`) or by making it.  **Repair:** a clause that the part of the liberal environment has no
token of an entry that the rest made (`Disjoint (tkn ((E.liberal M sem F).part x.env)) x.priv`, in
`FwdAt` or in `BackInv`).  With it, the other open points of this case: the heaps (as in
`FeeAfterQuietOk`; for a take from the table of the pool the lazy whole before has the part taken);
a binding first (`LzBd`, through a middle state of `Env.late`) when the label, renamed, gives a name
that a stand-in of `pre` stands for (the table of the lazy pool may name it: `Proph` says only that
the lazy environment has not seen it); the take from a private copy (excluded by `CopyKept` at a copy
that is free; at a copy that is held the entry read is that of the table of the pool); the write of an
entry of the table of the pool by a `release` or a `stop` (`tbl`, `dirty`, `dirtyTh`); a `fork` or a
`newlock` (the new renaming moves the name made off the names of the lazy side, as in `fee_start`). -/
def FeeAfterNodeOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lab : SSA.Pool.Lbl 𝔸 W Fml) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z →
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N (.node lab) acc q' → q'.1 = q.1 →
    BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N (.node lab) acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env) →
    q'.2.2.free = q.2.2.free → q'.2.2.priv = q.2.2.priv →
    Move sem σr q.2.1 (.node lab) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' →
    Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Zr)).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    q.1.pool ≠ FMap.empty →
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end SSA.Vf0941925.SC.Pool
