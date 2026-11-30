module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS
open Iris.ProgramLogic

theorem iris_primStep_iff {e result : Expr} {heap next : Heap} {children : List Expr}
    {obs : List Empty} :
    PrimStep.primStep (e, heap) obs (result, next, children) ↔
      obs = [] ∧ ContextStep e heap result next children := by
  change BaseStep.ContextStep (Ectx := Context) obs children heap next e result ↔ _
  constructor
  · intro step
    cases step with
    | @intro _ _ context h => exact ⟨h.1, .fill context h.2⟩
  · rintro ⟨obsEmpty, step⟩
    cases step with
    | fill context h => exact BaseStep.ContextStep.ofBaseStep context ⟨obsEmpty, h⟩

theorem iris_stuck_fill (context : Context) (heap : Heap) :
    PrimStep.Stuck (context.fill Expr.stuck, heap) := by
  change PrimStep.Stuck (EvContext.fill context Expr.stuck, heap)
  apply Language.Context.stuck_fill (K := EvContext.fill context)
  apply EctxLanguage.primStep_stuck_of_baseStep_stuck
  · exact ⟨rfl, fun _ _ _ _ step => stuck_not_headStep step.2⟩
  · apply EctxItemLanguage.subredexes_are_values
    intro frame e eq
    change Expr.stuck = frame.fill e at eq
    cases frame <;> simp [Expr.stuck, ContextItem.fill] at eq
    rw [← eq.1]
    rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
