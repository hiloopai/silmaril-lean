module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.UnconditionalRewrite

public section

namespace Silmaril.Milawa.Level11.Rewrite.Unconditional

/-- Rebuild the old head from the checked forward residual in the original
caller context. Preserve the exact tail appeals. -/
theorem first_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : FirstMode} {old current : Goals} (tables : Level9.Wrapper.checkContext ctx = true)
    (guard : firstOk ctx worlds selection mode old current = true) (input : GoalVector ctx current) :
    ∃ output : GoalVector ctx old, output.proofs.drop 1 = input.proofs.drop 1 :=
  Proofs.first_witness tables guard input

/-- Rebuild one checked old goal per forward residual in source order,
including unchanged rows. -/
theorem all_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : AllMode} {old current : Goals} (tables : Level9.Wrapper.checkContext ctx = true)
    (guard : allOk ctx worlds selection mode old current = true) (input : GoalVector ctx current) :
    Nonempty (GoalVector ctx old) :=
  Proofs.all_witness tables guard input

end Silmaril.Milawa.Level11.Rewrite.Unconditional
