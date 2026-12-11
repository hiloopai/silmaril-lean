module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Thms

/-! # Soundness and completeness of finite primitive executions -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths

open Silmaril.Elgot SmallStep Comparison Silmaril.Semantics.NondeterministicTrace

universe u
variable {V K F α W R : Type u} {M : Type u → Type u}
  [DecidableEq V] [DecidableEq K] [Monoid W]
  [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (E : TraceView M W)

section OneLanguage

variable (m : Model F M α) (g : CFG V K F) (σ : V → α) (π : Transfer V K α → R)

theorem rtlLeast_eq :
    rtlLeast E m g σ π = E.read (π <$> denoteRTL m g σ) := by
  rw [rtlLeast, E.least_eq_read, project_iter]
  rfl

omit [LawfulMonad M] [LawfulElgotMonad M] in
theorem ssaLeast_eq : ssaLeast E m g σ = E.read (denoteSSA m g σ) :=
  E.least_eq_read _ _

theorem rtlAdequate : rtlPaths E m g σ π = rtlLeast E m g σ π := by
  rw [rtlPaths, rtlLeast, E.paths_eq_read, E.least_eq_read, rtl_group]

theorem ssaAdequate : ssaPaths E m g σ = ssaLeast E m g σ := by
  rw [ssaPaths, ssaLeast, E.paths_eq_read, E.least_eq_read, ssa_group]

/-- Every outcome in the least block solution has a finite primitive
derivation, and conversely. Taking `π = id` also compares final stores. -/
theorem rtl_mem_iff (s : E.Input) (r : E.Result R) (w : W) :
    (r, w) ∈ rtlLeast E m g σ π s ↔
      Finite.Runs (E.transitions (tick m (resume (mutable g.blocks π))))
        (E.init (.exec (g.entry, σ)) s) r w := by
  rw [← rtlAdequate]
  rfl

theorem ssa_mem_iff (s : E.Input) (r : E.Result (K × α)) (w : W) :
    (r, w) ∈ ssaLeast E m g σ s ↔
      Finite.Runs (E.transitions (tick m (resume (lexical g.blocks σ))))
        (E.init (.exec (g.entry, σ)) s) r w := by
  rw [← ssaAdequate]
  rfl

end OneLanguage

variable (m : PairModel F M α) (g : CFG V K F) (ρ : V × Nat → α)

theorem least_version :
    ssaLeast E m.val (version g).graph ρ = rtlLeast E m.val g (fun x => ρ (x, 0)) obs := by
  rw [ssaLeast_eq, rtlLeast_eq, denote_version]

/-- Equivalence of finite operational observations across the actual
packet compiler, with no bound on back edges. Path lengths may change. -/
theorem paths_version :
    ssaPaths E m.val (version g).graph ρ = rtlPaths E m.val g (fun x => ρ (x, 0)) obs := by
  rw [ssaAdequate, rtlAdequate, least_version]

/-- The diagonal of the square, for each external state, outcome and log. -/
theorem normalized_mem_iff (s : E.Input) (r : E.Result (K × α)) (w : W) :
    (r, w) ∈ rtlLeast E m.val g (fun x => ρ (x, 0)) obs s ↔
      Finite.Runs (E.transitions (tick m.val (resume (lexical (version g).graph.blocks ρ))))
        (E.init (.exec ((version g).graph.entry, ρ)) s) r w := by
  rw [← least_version E m g ρ, ssa_mem_iff]

/-- With executable option primitives, least-solution membership for a
full mutable result is exactly success at some finite machine budget. -/
theorem rtlLeast_iff_runFuel (model : Model F Option α) (σ : V → α) (t : Transfer V K α) :
    (t, .unit) ∈ rtlLeast TraceView.part (toPartModel model) g σ id .unit ↔
      ∃ fuel, runFuel model g fuel σ = some t := by
  rw [rtlLeast_eq, denoteRTL_eq_run, id_map]
  exact mem_run_iff_runFuel model g σ t

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
