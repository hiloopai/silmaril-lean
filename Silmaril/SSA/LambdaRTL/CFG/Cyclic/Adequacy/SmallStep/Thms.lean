module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Thms
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep

/-! # Grouping single primitive transitions into simultaneous block equations -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep

open Silmaril.Elgot
universe u
variable {V K F α R : Type u} {M : Type u → Type u}
  [DecidableEq V] [DecidableEq K] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (m : Model F M α) (bs : List (K × Block V K F)) (a : Call V K F α)

/-- Iterate the primitive machine from any mutable block entry, projecting
only at a missing label. Use `id` to retain the whole store. -/
theorem rtl_group (π : Transfer V K α → R) :
    iter (tick m (resume (mutable bs π))) (.exec a) = iter (rtlOutputs m bs π) a :=
  Proofs.rtl m bs a π

/-- The lexical machine enters labels in the captured environment. -/
theorem ssa_group (ρ : V → α) :
    iter (tick m (resume (lexical bs ρ))) (.exec a) = iter (ssaSystem m bs ρ) a :=
  Proofs.ssa m bs a ρ

theorem project_iter (π : Transfer V K α → R) :
    iter (rtlOutputs m bs π) a = π <$> iter (rtlSystem m bs) a :=
  Proofs.projected m bs a π

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep
