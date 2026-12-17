module

public import Silmaril.SSA.RunCong.Closed.Defs
public import Silmaril.SSA.Refinement.SchedulerAdequacy.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Simulation

/-! The stationary scheduler simulation in terms of Krishnaswami’s state validity. -/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

open Refinement.ClosedOutcomes

variable {st st' : St A S X} {σ σ' : Cfg A S W F X} {B D' : Finset A} {w' : W}

namespace RelRuns

/-- The existing invariant on every stationary prefix is exactly the one
using `Valid`. This holds mid-run and keeps the original indexed post. -/
theorem iff_related : RelRuns M sem Q t g D st w σ ↔ Related M sem Q t g D st w σ :=
  RunCong.Closed.Proofs.iff_related

/-- Start at any fitting whole with known run ids and validity at this state. -/
theorem init (hv : Valid M sem (Env.still X g) Q (fun _ => ∅) t (D, Cfg.closed t c p, .unit))
    (fit : FitsAt sem (Cfg.closed t c p) g (w, τ)) (ids : τ.2.2.dom ⊆ D) (ht : t ∈ D) :
    RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p) :=
  RunCong.Closed.Proofs.init hv fit ids ht

/-- Start from the tree triple at any eligible reservation, without W1. -/
theorem of_validRuns (hv : ValidRuns M sem Q (fun _ => ∅) s c p) (hs : s ⊆ D)
    (start : Start (Env.still X g) D Tbl.nil t p none .unit)
    (fit : FitsAt sem (Cfg.closed t c p) g (w, τ)) :
    RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p) :=
  iff_related.mpr (Refinement.SchedulerAdequacy.of_validRuns hv hs start fit)

/-- Realize the given fresh scheduler step. A join may first retire its child. -/
theorem forward (hr : RelRuns M sem Q t g D st w σ)
    (step : M.PoolStep st w B st' w') (fresh : Disjoint B D) :
    ∃ D₁ σ₁ D₂ σ₂, RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D₂ σ₂ ∧
      RelRuns M sem Q t g D₂ st' w' σ₂ := by
  simpa only [iff_related] using (iff_related.mp hr).forward step fresh

/-- A silent retirement strictly decreases the live count. Every other step
is a scheduler step with the same private names. -/
theorem backward (hr : RelRuns M sem Q t g D st w σ) (step : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ RelRuns M sem Q t g D' st w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ st' w', M.PoolStep st w B st' w' ∧ RelRuns M sem Q t g D' st' w' σ' := by
  simpa only [iff_related] using (iff_related.mp hr).backward step

end RelRuns
end SSA.Pool
