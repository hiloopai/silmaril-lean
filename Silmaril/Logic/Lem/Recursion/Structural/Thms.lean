module

public import Silmaril.Logic.Lem.Recursion.Structural.Defs
public import Silmaril.Logic.Lem.Recursion.Partial.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Structural

/-! # Soundness of structural admission, uniformly in the old model -/

public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  (g : Group F S) (h : g.structural = true) (M : Model F) (δ : TyEnv n)

/-- Bounded execution for any decreasing natural rank. -/
@[expose] def evalBound {μ : Key S δ → Nat} (dec : g.Decreases M (fun x y => μ x < μ y)) :
    Table S δ Id :=
  fun x => (g.eval M δ (μ x + 1) x).get (g.eval_isSome M δ dec _ x (Nat.lt_succ_self _))

theorem evalBound_eq {μ : Key S δ → Nat} (dec : g.Decreases M (fun x y => μ x < μ y))
    (total : g.Total M δ) : g.evalBound M δ dec = g.solution M δ total := by
  funext x
  exact (total.completes x _
    ((g.mem_denote_iff M δ x _).mpr ⟨μ x + 1, (Option.some_get _).symm⟩)).symm

include h

theorem structural_decreases : g.Decreases M (fun x y : Key S δ => rank x < rank y) :=
  Proofs.structural_decreases M δ g h

theorem structural_total : g.Total M δ :=
  g.total_of_decreases M δ (measure rank).wf (g.structural_decreases h M δ)

/-- Executable table with a proven depth bound and no default branch. -/
@[expose] def evalStructural : Table S δ Id :=
  g.evalBound M δ (g.structural_decreases h M δ)

theorem evalStructural_eq :
    g.evalStructural h M δ = g.solution M δ (g.structural_total h M δ) :=
  g.evalBound_eq M δ _ _

theorem ranked_of_structural : g.ranked = true :=
  decide_eq_true fun i => Bool.or_eq_true_iff.mpr (.inl (of_decide_eq_true h i))

omit h
variable (ok : g.ranked = true)
include ok

/-- Forwarding cannot form a cycle without a strict decrease. -/
theorem ranked_decreases : g.Decreases M (fun x y : Key S δ => g.height x < g.height y) :=
  Proofs.ranked_decreases M δ g ok

theorem ranked_total : g.Total M δ :=
  g.total_of_decreases M δ (measure g.height).wf (g.ranked_decreases M δ ok)

end Silmaril.Logic.Lem.Recursion.Group
