module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Institution.Thms
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset

/-! # Primitive deductions, powerset least solutions and normalization -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset

open SmallStep Comparison Paths Silmaril.Semantics.NondeterministicTrace

universe u
section Deductions
variable {V K F α R : Type u} [DecidableEq V] [DecidableEq K]

section Local
variable (m : Model F SetM α) (g : CFG V K F) (σ : V → α)

/-- The upper left corner of `powersetSquare` admits exactly these
finite primitive deductions, with projection `obs`. -/
theorem rtlPaths_iff (π : Transfer V K α → R) (r : R) :
    (r, .unit) ∈ rtlPaths TraceView.sets m g σ π .unit ↔ RunsRTL m g σ π r :=
  Proofs.paths_iff _ _ _ _

theorem ssaPaths_iff (r : K × α) :
    (r, .unit) ∈ ssaPaths TraceView.sets m g σ .unit ↔ RunsSSA m g σ r :=
  Proofs.paths_iff _ _ _ _

theorem rtlLeast_iff (π : Transfer V K α → R) (r : R) :
    (r, .unit) ∈ rtlLeast TraceView.sets m g σ π .unit ↔ RunsRTL m g σ π r := by
  rw [← rtlAdequate, rtlPaths_iff]

theorem ssaLeast_iff (r : K × α) :
    (r, .unit) ∈ ssaLeast TraceView.sets m g σ .unit ↔ RunsSSA m g σ r := by
  rw [← ssaAdequate, ssaPaths_iff]

/-- An internal transfer can never be a returned result. -/
theorem external (r : K × α) (h : RunsRTL m g σ obs r) : g.blocks.lookup r.1 = none :=
  Proofs.external m g σ r h

end Local

variable (m : PairModel F SetM α) (g : CFG V K F) (ρ : V × Nat → α) (r : K × α)

/-- Normalization preserves and reflects finite primitive executions. -/
theorem version_iff :
    RunsSSA m.val (version g).graph ρ r ↔ RunsRTL m.val g (fun x => ρ (x, 0)) obs r := by
  rw [← ssaPaths_iff, ← rtlPaths_iff, paths_version]

/-- The source least solution consists exactly of the exits reached
by finite primitive derivations of the normalized program. -/
theorem normalized_iff :
    (r, .unit) ∈ rtlLeast TraceView.sets m.val g (fun x => ρ (x, 0)) obs .unit ↔
      RunsSSA m.val (version g).graph ρ r :=
  (rtlLeast_iff _ _ _ _ _).trans (version_iff m g ρ r).symm

end Deductions

variable {V K F α : Type} [DecidableEq V] [DecidableEq K]

private theorem outcomes_eq {A : Type} (x y : TraceView.sets.Observations A) :
    x = y ↔ ∀ a : A, (a, .unit) ∈ x .unit ↔ (a, .unit) ∈ y .unit :=
  ⟨fun h _ => by rw [h], fun h => funext fun _ => Set.ext fun ⟨a, _⟩ => h a⟩

/-- A model satisfies the denotational equation between two normalized
graphs iff precisely the same public exits have finite primitive
deductions in the two mutable sources, for each common input. -/
theorem normalized_sat (m : PairModel F SetM α) (g h : CFG V K F) :
    let P := (denotational TraceView.sets V K α).lexical
    (P.room Eq ⟨F⟩).Sat ⟨m⟩ (P.of (version g), P.of (version h)) ↔
      ∀ σ r, RunsRTL m.val g σ obs r ↔ RunsRTL m.val h σ obs r :=
  forall_congr' fun σ => (outcomes_eq _ _).trans <| forall_congr' fun r => iff_congr
    ((ssaLeast_iff _ _ _ _).trans (version_iff m g (fun x => σ x.1) r))
    ((ssaLeast_iff _ _ _ _).trans (version_iff m h (fun x => σ x.1) r))

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset
