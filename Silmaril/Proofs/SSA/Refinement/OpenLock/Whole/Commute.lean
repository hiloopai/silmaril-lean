module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shift
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Wait

/-! Match a stuck endpoint of Krishnaswami's two-acquire simulation with one whole cell. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}
variable {T : Tbl A W F} {tk : FMap A F} {out : FMap A (X × Part A W F)}
  {rest p' v : Part A W F}

private theorem mid_wait [MulAction (FinPerm A) E.Q]
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    {B : Finset A} (ne : ℓ ≠ m)
    (one : Join a (cell W ℓ (LCell.full false R)) p ∨ Join a (cell W m (LCell.full false R)) p)
    (tab : T.lk.val ℓ = some (R', .held)) (held : Held sem ℓ R' v p' p) :
    let src : Cfg A S W F X := ⟨T, FMap.single t (acquireN m r, p'), tk, out, rest⟩
    let dst : Cfg A S W F X := ⟨T.lkIns ℓ (R', .free v), FMap.single t (pair m ℓ r, p), tk, out, rest⟩
    GoodRev M sem D src (E.part q) → (sys M sem E).Dead (D, src, q) →
      Known E B dst q → Fits sem dst (E.part q) → Pool.StuckAt M sem E B dst q q := by
  intro src dst good dead known fit
  have same : dst.lk.val m = src.lk.val m := by simp [src, dst, Tbl.lkIns, ne.symm]
  rcases one with l | k
  · have endDead : (sys M sem E).Dead (D, dst, q) := wait same
      (fun b => (moves (c := pair m ℓ r) (d := acquireN m r) held tab l b).mp) good dead
    exact ⟨B, dst, .refl _, Finset.singleton_ne_empty _, dead_names hW hE hsem known endDead⟩
  · obtain ⟨_, avail⟩ := free fit (FMap.val_single_self ..) k
    obtain ⟨_, st⟩ := acquire_steps good (FMap.val_single_self ..) (same.symm.trans avail)
    exact (dead.2 _ (.inl st)).elim

private theorem endpoint [MulAction (FinPerm A) E.Q]
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (ne : ℓ ≠ m)
    (one : Join a (cell W ℓ (LCell.full false R)) p ∨ Join a (cell W m (LCell.full false R)) p)
    {i : ℕ} {u w : Finset A × Cfg A S W F X × E.Q} (rel : AARel sem E t ℓ m r p i u w)
    (hg : GoodRev M sem u.1 u.2.1 (E.part u.2.2))
    (hk : Known E w.1 w.2.1 w.2.2) (fit : Fits sem w.2.1 (E.part w.2.2))
    (live : u.2.1.pool.dom ≠ ∅) (dead : (sys M sem E).Dead u) :
    Pool.StuckAt M sem E w.1 w.2.1 w.2.2 u.2.2 := by
  cases rel with
  | start =>
    rcases one with l | k
    · obtain ⟨_, st⟩ := full_steps hg (FMap.val_single_self ..) l
      exact (dead.2 _ (.inl st)).elim
    · exact take_wait hW hE hsem ne k hg dead hk fit
  | mid _ _ tab held => exact mid_wait hW hE hsem ne one tab held hg dead hk fit
  | done _ eq =>
    rcases u with ⟨_, _, _⟩
    rcases w with ⟨_, _, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨_, _, .refl _, live, dead_names hW hE hsem hk dead⟩

theorem commute_shows (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (ne : ℓ ≠ m)
    (one : Join a (cell W ℓ (LCell.full false R)) p ∨ Join a (cell W m (LCell.full false R)) p)
    (left : M.SafeDRev sem (fun _ => Set.univ) Sp s (pair ℓ m r) p)
    (right : M.SafeDRev sem (fun _ => Set.univ) Sp s (pair m ℓ r) p) :
    ShowsStuckS M sem Sp s (pair ℓ m r) (pair m ℓ r) p := by
  rintro E _ B q t T o sub start token fit q' ⟨d, σ, path, live, dead⟩
  have sim := aa_isim (M := M) (E := E) (t := t) (r := r) (AcqThen.of_safeDRev right)
  have init : AARel sem E t ℓ m r p 2 (B, Cfg.one T t (pair ℓ m r) p o, q)
      (B, Cfg.one T t (pair m ℓ r) p o, q) := .start (Finset.Subset.refl _)
  obtain ⟨⟨_, _, _⟩, _, path', rel⟩ := sim.reach init path
  have hg := GoodRev.reach path (good_one_of_safeDRev left sub token fit)
  have hf := GoodRev.reach path' (good_one_of_safeDRev right sub token (fits_one_iff.mp fit))
  have hk := Known.reach hW path' (start.known (right.supports.mono sub))
  exact OpenLock.StuckAt.prepend (endpoint hW hE hsem ne one rel hg hk hf.fits live dead) path'

end SSA.Refinement.OpenLock.Whole.Proofs
