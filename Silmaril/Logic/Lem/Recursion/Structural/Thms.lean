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

include h

theorem structural_decreases : g.Decreases M (fun x y : Key S δ => rank x < rank y) :=
  Proofs.structural_decreases M δ g h

theorem structural_total : g.Total M δ :=
  g.total_of_decreases M δ (measure rank).wf (g.structural_decreases h M δ)

/-- Executable table with a proven depth bound and no default branch. -/
@[expose] def evalStructural : Table S δ Id :=
  fun x => (g.eval M δ (rank x + 1) x).get
    (g.eval_isSome M δ (g.structural_decreases h M δ) _ x (Nat.lt_succ_self _))

theorem evalStructural_eq :
    g.evalStructural h M δ = g.solution M δ (g.structural_total h M δ) := by
  funext x
  exact ((g.structural_total h M δ).completes x _
    ((g.mem_denote_iff M δ x _).mpr ⟨rank x + 1, (Option.some_get _).symm⟩)).symm

end Silmaril.Logic.Lem.Recursion.Group
