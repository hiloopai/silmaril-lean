module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.UnconditionalRewrite

public section

namespace Silmaril.Milawa.Level11.Rewrite.Unconditional

theorem forward_rowOk {ctx : Context} {worlds : List World} {selection : Selection}
    {original : Clause} {out : ForwardResult} (made : forward ctx worlds selection original = some out)
    (fast : Bool) : rowOk ctx worlds selection (out.mode fast) original out.result = true :=
  Proofs.forward_rowOk made fast

/-- Compile the exact supplied singleton residual and record the selected
world computation and builder result. -/
theorem row_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : FirstMode} {before after : Clause} (ready : Level9.Wrapper.SourceContext ctx)
    (guard : rowOk ctx worlds selection mode before after = true)
    (input : GoalVector ctx [after]) :
    ∃ (child parent : Level1.Appeal) (output : GoalVector ctx [before]),
      input.proofs = [child] ∧ output.proofs = [parent] ∧
        RowWitness ctx worlds selection before after child parent :=
  Proofs.row_witness ready guard input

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
