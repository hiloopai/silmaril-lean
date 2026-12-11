module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Comparison.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Thms
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Blocks

/-! # Adequacy and normalization of the simultaneous block equations -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy

open Silmaril.Elgot Comparison

universe u
variable {V K F α : Type u} {M : Type u → Type u}
  [DecidableEq V] [DecidableEq K] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

/-- Execution and denotation agree on the *full* RTL computation. -/
theorem denoteRTL_eq_run (m : Model F M α) (g : CFG V K F) (σ : V → α) :
    denoteRTL m g σ = Cyclic.run m g σ :=
  Proofs.rtl m g σ

/-- No lexical scoping hypothesis is needed to compare the two SSA readings. -/
theorem denoteSSA_eq_run (m : Model F M α) (g : CFG V K F) (ρ : V → α) :
    denoteSSA m g ρ = Cyclic.runSSA m g ρ :=
  Proofs.ssa m g ρ

/-- Normalization preserves the whole *observable* Kleisli computation.
Nonzero input versions are unconstrained. -/
theorem denote_version (m : PairModel F M α) (g : CFG V K F) (ρ : V × Nat → α) :
    denoteSSA m.val (version g).graph ρ = obs <$> denoteRTL m.val g (fun x => ρ (x, 0)) := by
  rw [denoteSSA_eq_run, denoteRTL_eq_run]
  exact (Versioning.run_commutes m.val m.property g ρ).symm

/-- The inverse uses fresh names and the lexical packet discipline. -/
theorem denote_deversion [Infinite V] (m : PairModel F M α) (g : LexicalGraph V K F)
    (ρ : V × Nat → α) :
    obs <$> denoteRTL m.val (deversion g) (fun x => ρ (x, 0)) = denoteSSA m.val g.graph ρ := by
  rw [denoteRTL_eq_run, denoteSSA_eq_run]
  exact observe_deversion_runSSA m g ρ

/-- To compare selected final registers, first make those reads explicit
at each external exit. This changes the interface before normalization. -/
theorem denote_liveOut (m : PairModel F M α) (fields : K → List V) (g : CFG V K F)
    (ρ : V × Nat → α) :
    denoteSSA m.val (version (LiveOut.attach fields g)).graph ρ =
      (obs ∘ LiveOut.project m.val fields) <$> denoteRTL m.val g (fun x => ρ (x, 0)) := by
  rw [denoteSSA_eq_run, denoteRTL_eq_run]
  exact LiveOut.versioned_run_project m.val m.property fields g ρ

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy
