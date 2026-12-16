module

public import Silmaril.SSA.Refinement.ClosedOver.Safety
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOver.Framed
import Silmaril.Proofs.SSA.Refinement.ClosedOver.Comparison

/-!
# Framed exits from local SC validity

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/later.md` §8,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
New proofs for his non-atomic scheduler. See `docs/ssa/ssa-v2/comparisons/closed-over.md`.
-/

public section

namespace SSA.Refinement.ClosedOver

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- Every exiting RA run has a representative avoiding F, with a completed SC run
using the same binders. Its main outbox entry satisfies Post at that run's final index.
Every initial submemory of the idle frame remains in both exits. -/
theorem Linked.exits {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
    (inv : Linked R sem Post t₀ g D c m σ) (hex : RPoolExitsV R.MR c m B x V m') (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁ D' σ' pm f τ τ', Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      RunG M sem g D σ B₁ D' σ' ∧ σ'.pool.dom = ∅ ∧
      FitsAt sem σ' g (R.erase m₁, τ') ∧ σ'.out.val t₀ = some (x₁, (R.erase pm, τ)) ∧
      (x₁, (R.erase pm, τ)) ∈ Post D' ∧ R.Cur V₁ pm ∧ Join pm f m₁ ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f ∧ Sub q m' :=
  Proofs.exits inv hex F

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
  {p f m m' : Mem} {V V' : RA.View 𝔸} {B : Finset 𝔸} {x : X}

/-- Even the unrenamed exit keeps f. In a fresh representative, the memory is
(pm · r) · f. The final view extends V and is current on the main's part pm. -/
theorem exits_frame (hv : ValidRuns M sem Post (fun _ => ∅) s c (R.erase p, emp))
    (hj : Join p f m) (hc : R.Cur V p)
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m') (F : Finset 𝔸) :
    Sub f m' ∧ ∃ B₁ x₁ V₁ m₁ D' pm r p' τ,
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧
      RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B₁ x₁ V₁ m₁ ∧
      Join p' f m₁ ∧ Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧
      s ⊆ D' ∧ (x₁, (R.erase pm, τ)) ∈ Post D' :=
  Proofs.exits_frame hv hj hc hex F

variable {P : Set W} {Q : Set (X × Part 𝔸 W Fml)}

/-- A fixed SC return post lifts to the original framed RA triple with final view. -/
theorem poolTripleV (hv : ∀ h ∈ P, ∃ s, ValidRuns M sem (fun _ => Q) (fun _ => ∅) s c (h, emp)) :
    R.PoolTripleV (St.init (Tree.forget c)) (R.upPre P) (plusR (R.upQ (fun _ => Q) ∅)) :=
  Proofs.poolTripleV hv

/-- Discard the final view when the fixed return post has finite support. -/
theorem poolTripleF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hv : ∀ h ∈ P, ∃ s, ValidRuns M sem (fun _ => Q) (fun _ => ∅) s c (h, emp)) :
    R.PoolTripleF (St.init (Tree.forget c)) P (Machine.plus Q) :=
  (poolTripleV (R := R) hv).poolTripleF_plus hQ

variable {d : Tree (thrSigF 𝔸 Fml S).R X} {h : W}

/-- Mutual refinement in the five-clause SC order implies agreement after
RA erasure, including the separate deadlock test. The SC comparison uses I0. -/
theorem equiv (h0 : ∀ a w, M.step a w ≠ some ∅)
    (eq : NoFault.EquivS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hc : R.CurAt V h m) :
    let a := (St.init (Tree.forget c), Views.init V)
    let b := (St.init (Tree.forget d), Views.init V)
    ¬ RPoolFaults R.MR a m ∧ ¬ RPoolFaults R.MR b m ∧
      (outR R.MR a m).map (fun O => Option.map R.eraseRun '' O) =
        (outR R.MR b m).map (fun O => Option.map R.eraseRun '' O) ∧
      (RPoolDeadlocks9BA R.MR a m ↔ RPoolDeadlocks9BA R.MR b m) :=
  Proofs.equiv h0 eq hv hc

end SSA.Refinement.ClosedOver
