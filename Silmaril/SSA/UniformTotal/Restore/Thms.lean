module

public import Silmaril.SSA.UniformTotal.Meet.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import Silmaril.Proofs.SSA.UniformTotal.Restore

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.TotalBounds

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m m' : WithTop ℕ} {O : Finset ℕ}

variable {R : F} {ℓ : A}

omit [(k : S.Kind) → Nominal A (S.Arg k)] [Nominal A X] in
/-- Two pool steps restore the original table, physical part and observer.
A larger name reservation is allowed. -/
theorem restore_path {T : Tbl A W F} {t : A} {o : Option F} {E : Env A W F X} {q : E.Q}
    (mem : emp ∈ sem R) (part : p = cell W ℓ (LCell.full true R))
    (fit : Fits sem (Cfg.one T t (releaseN ℓ (acquireN ℓ c)) p o) (E.part q)) :
    ∃ K, D ⊆ K ∧ (sys M sem E).SReach (D, Cfg.one T t (releaseN ℓ (acquireN ℓ c)) p o, q)
      (K, Cfg.one T t c p o, q) :=
  Proofs.restore_path mem part fit

/-- If both sides are valid, every observation of the continuation is
available after releasing and reacquiring the whole lock. -/
theorem restore_le (hW : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (mem : emp ∈ sem R) (part : p = cell W ℓ (LCell.full true R))
    (hc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hb : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (releaseN ℓ (acquireN ℓ c)) p) :
    LeRet M sem D c (releaseN ℓ (acquireN ℓ c)) p :=
  Proofs.restore_le hW he hs mem part hc hb

/-- Release erases the level. A successful reacquisition inserts it even
when it was absent initially. The empty invariant gives back exactly the input part. -/
theorem restore_total {x : X} {Q : PostT A W F X} (inv : sem R = {emp})
    (part : p = cell W ℓ (LCell.full true R)) (known : ℓ ∈ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (low : Below (lvl R) m (O.erase (lvl R)))
    (post : (x, p) ∈ Q (insert (lvl R) O) D) :
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D (releaseN ℓ (acquireN ℓ (Tree.ret x))) p m O :=
  Proofs.restore_total inv part known hx low post

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- A held whole lock fits an observer even without a resource in the lock table. -/
theorem held_start (prec : Precise sem R) :
    HasStart S X sem D (cell W ℓ (LCell.full true R)) :=
  Proofs.held_start prec

end SSA.Pool.TotalBounds
