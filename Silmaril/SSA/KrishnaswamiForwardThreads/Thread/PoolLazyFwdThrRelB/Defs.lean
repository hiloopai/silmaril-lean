module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRelA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRelB.lean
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

/-- The lock of the `release`, as the lazy rest has it. -/
def ftrN (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (ℓ : 𝔸) : 𝔸 := (bdPerm pre)⁻¹ (θ ℓ)

/-- The part of the `release`, as the lazy rest has it. -/
def ftrPart (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (r : Part 𝔸 W Fml) : Part 𝔸 W Fml :=
  ((bdPerm pre)⁻¹ * θ) • r

/-- **The part may not be put in the table of the pool yet**: the clause `dirty` of `FwdAt` of the
copy at `n` with the part `rl` that the `release` would leave in the own table: the label names a
stand-in that is not bound or one of the liberal environment that is not made; or the part has a cell
of a private copy of a lock that would be free (the lock `n` itself, or one that is free already); or
a token that is parked. -/
def FtrDirty {Q : Type u} (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) (n : 𝔸)
    (rl : Part 𝔸 W Fml) : Prop :=
  ¬ Disjoint (Lbl.release n rl : SSA.Pool.Lbl 𝔸 W Fml).names (x.wait ∪ x.env.free) ∨
    (∃ ℓ' ∈ rl.2.2.1.dom, ℓ' ∉ x.priv ∧
      (ℓ' = n ∨ ∃ (R' : Fml) (p' : Part 𝔸 W Fml), x.pool.lk.val ℓ' = some (R', .free p'))) ∨
    ¬ Disjoint (tkn rl) (tkn x.park)

/-- **The statement of `FwdThrReleaseOk` with a condition `C θ pre x ℓ r`** on the lock `ℓ` and the
part `r` of the `release`. -/
def FtrCaseOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (C : FinPerm 𝔸 → List (𝔸 × 𝔸) → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) → 𝔸 →
      Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (ℓ : 𝔸) (r : Part 𝔸 W Fml) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    C θ pre x ℓ r →
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes (.node (.release ℓ r) : MvLbl 𝔸 W Fml Zr) l₀ →
    BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.node (.release ℓ r) : MvLbl 𝔸 W Fml Zr) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end

end SSA.V13afee2b.SC.Pool
