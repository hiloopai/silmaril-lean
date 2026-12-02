module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Compiler

@[expose] public section

namespace Silmaril.Milawa.Level8

/-- Compile the ordered EqTrace under the trace's hypbox, then reverse the
relation in place. ASSUMPTIONS consumes no forced proofs. -/
def assumptionsRecipe (h : TraceHeader) (extras : EqTrace.Tree) :
    Option (EqTrace.Recipe h.formula) := do
  if same : extras.ends = h.reversedEndpoints then
    let proof ← EqTrace.compileTree h.box extras
    let ordered := cast (congrArg (fun ends => EqTrace.Recipe (ends.formula h.box)) same) proof
    return EqTrace.swapRelation h.box.formula h.iffp h.rhs h.lhs ordered
  else none

/-- The EqTrace builder inputs and the exact relation symmetry and PEQUAL
transitivity facts used by the final reversal. -/
def AssumptionsFacts (ctx : Context) (h : TraceHeader) (extras : EqTrace.Tree) : Prop :=
  ∀ recipe, assumptionsRecipe h extras = some recipe → recipe.inputsOk ctx = true

end Silmaril.Milawa.Level8
