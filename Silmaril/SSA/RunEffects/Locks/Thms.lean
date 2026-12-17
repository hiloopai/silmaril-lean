module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.Proofs.SSA.RunEffects.Locks

/-!
# Whole and shared acquisition

Independent proofs for Neel Krishnaswami’s *ssa-v2*, decision 71.
A full unheld cell ensures progress through the acquisition. The continuation
has its own nonblocking obligation.
-/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

open SepAlg

variable {ℓ : A} {R : F} {p₀ : Part A W F}

/-- All fitting starts, including any number of environment moves before acquisition. -/
theorem Nb.acquire (hw : NomSepAlg.W1 A W)
    (full : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (sup : Supports (↑D : Set A) (acquireN ℓ c))
    (next : ∀ r ∈ sem R, ∀ a p', Join p₀ (cell W ℓ (LCell.full true R)) a → Join a r p' →
      Nb M sem Sp (D ∪ supp r) c p') :
    Nb M sem Sp D (acquireN ℓ c) p :=
  Proofs.nb_acquire hw full sup next

theorem Nb.acquire_ret {x : X} (hw : NomSepAlg.W1 A W)
    (full : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (sup : Supports (↑D : Set A) (acquireN ℓ (Tree.ret x) : Tree (thrSigF A F S).R X)) :
    Nb M sem Sp D (acquireN ℓ (Tree.ret x)) p :=
  Nb.acquire hw full sup (fun _ _ _ _ _ _ => NoFault.avoids_ret Observations.dead_laws.2)

omit [∀ k, Nominal A (S.Arg k)] in
/-- A stationary observer holds the complementary share. Even an immediate release cannot help. -/
theorem not_nb_share {x : ℚ} (hx : 0 < x) (lt : x < 1) (hr : Precise sem R) :
    ¬ Nb M sem (fun _ => ∅) D (acquireN ℓ c) (cell W ℓ ⟨x, false, R, hx, lt.le⟩) :=
  Proofs.not_nb_share hx lt hr

/-- With (I0) the same counterexample rules out all three effects. -/
theorem not_holds_share {x : ℚ} (hx : 0 < x) (lt : x < 1)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (hr : Precise sem R) (π : Pred) :
    ¬ Holds M sem (fun _ => ∅) D (acquireN ℓ c) (cell W ℓ ⟨x, false, R, hx, lt.le⟩) π := by
  intro h
  apply not_nb_share (M := M) (D := D) (ℓ := ℓ) (c := c) hx lt hr
  cases π <;> first | exact Ro.nb h | exact Det.nb h0 h | exact h

omit [∀ k, Nominal A (S.Arg k)] in
theorem not_nb_half (hr : Precise sem R) :
    ¬ Nb M sem (fun _ => ∅) D (acquireN ℓ c) (cell W ℓ (halfCell false R)) :=
  not_nb_share (x := 1/2) (by norm_num) (by norm_num) hr

theorem not_holds_half (h0 : ∀ a w, M.step a w ≠ some ∅) (hr : Precise sem R) (π : Pred) :
    ¬ Holds M sem (fun _ => ∅) D (acquireN ℓ c) (cell W ℓ (halfCell false R)) π :=
  not_holds_share (x := 1/2) (by norm_num) (by norm_num) h0 hr π

end SSA.RunEffects
