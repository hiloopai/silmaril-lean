module

public import Silmaril.SSA.TraceComparison.Precision.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Thms
import Silmaril.Proofs.SSA.TraceComparison.Pools

/-! Exact framing of pool observations and inclusion from segments.
New proofs for **Neel Krishnaswami**'s *ssa-v2*, (P1) and (P8),
using his frame simulations and cut comparison. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Pool

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ τ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {g : Option (Part 𝔸 W Fml)}

/-- At an exit the environment has already taken the framed result,
or the frame must be added back at the designated outbox entry. -/
theorem FrRel.ends_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    Ends M sem E D σ q σ' q' ↔
      Ends M sem (E.framed sem t f) D τ (q, g) σ' (q', none) ∨
      ∃ υ gf x p pf, Ends M sem (E.framed sem t f) D τ (q, g) υ (q', some gf) ∧
        υ.out.val t = some (x, p) ∧ Join p f pf ∧ σ' = υ.putOut t x pf :=
  TraceProofs.ends_iff r

/-- Project the environment position, regardless of who holds the frame. -/
theorem FrRel.covers_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    Covers M sem E D σ q q' ↔
      ∃ h, Covers M sem (E.framed sem t f) D τ (q, g) (q', h) :=
  TraceProofs.covers_iff r

/-- Divergence occurs at the same projected position. -/
theorem FrRel.divAt_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    DivAt M sem E D σ q q' ↔
      ∃ h, DivAt M sem (E.framed sem t f) D τ (q, g) (q', h) :=
  TraceProofs.divAt_iff r

/-- Infinitely many marked moves are preserved separately. -/
theorem FrRel.infs_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    Infs M sem E D σ q ↔ Infs M sem (E.framed sem t f) D τ (q, g) :=
  ⟨frame_sim.inf r, unframe_sim.inf r⟩

/-- For two safe trees, inclusion of their first segments at each
fitting start gives the full pool order. Node ends include the
actual continuation trees. No persistence premise is needed. -/
theorem LeS.of_segFam (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hp : supp p.1 ⊆ D)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (hle : ∀ (H : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) H.Q] (G : Finset 𝔸), H.Named G →
      ∀ q : H.FsQ, H.Fits p.1 q.1 →
        Seg.Obs.Le (M.segFam H G (Tree.fs 𝔸 (Tree.cut c)) (p.1, q))
          (M.segFam H G (Tree.fs 𝔸 (Tree.cut c')) (p.1, q))) :
    LeS M sem Sp D c c' p :=
  TraceProofs.of_segFam hW hE hI hsem hp hs hs' hle

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Table agreement and table goodness entail precise lock formulas
throughout the whole, hence also on every subpart. -/
theorem FitsAt.locksPrecise {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) : LocksPrecise sem z :=
  TraceProofs.locksPrecise h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Fitting discharges the owned-lock premise of pinned typed reflexivity. -/
theorem Fits.thread_locksPrecise {g p : Part 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : Fits sem σ g) (ht : σ.pool.val t = some (c, p)) : LocksPrecise sem p :=
  TraceProofs.thread_locksPrecise h ht

end Pool

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The negative example about typed equality cannot inhabit a fitting
pool. It does not challenge no-fault preservation for good pools. -/
theorem ReleaseTest.not_fits {σ : Pool.Cfg 𝔸 S W Fml X} {t i ℓ : 𝔸} {φ : Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (ht : σ.pool.val t = some (c, owns W i ℓ φ true))
    (g : Part 𝔸 W Fml) : ¬ Pool.Fits sem σ g :=
  fun h => imprecise i ℓ φ (h.thread_locksPrecise ht)

end SSA
