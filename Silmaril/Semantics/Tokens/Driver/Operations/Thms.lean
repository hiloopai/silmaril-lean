module

public import Silmaril.Semantics.Tokens.Driver.Operations.Defs

namespace Silmaril.Tokens.Driver

variable {C T E F R SO PO : Type}

/-- Existing source returns are unchanged when exposed through the typed runner. -/
@[simp] public theorem BagRunner.next_ofReturns (next : Next C T E R SO) (push : Push C T F R PO) :
    (BagRunner.ofReturns next push).next = next := by
  funext before reply after events
  exact propext ⟨fun ⟨_, step, _⟩ => step, fun step => ⟨[], step, rfl⟩⟩

/-- Existing parser returns are unchanged when exposed through the typed runner. -/
@[simp] public theorem BagRunner.push_ofReturns (next : Next C T E R SO) (push : Push C T F R PO) :
    (BagRunner.ofReturns next push).push = push := by
  funext token before reply after events
  exact propext ⟨fun ⟨_, step, _⟩ => step, fun step => ⟨[], step, rfl⟩⟩

end Silmaril.Tokens.Driver
