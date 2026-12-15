module

public import Silmaril.Wasm.Execution.Core.Instantiation
public import Silmaril.Wasm.Execution.Core.Inversion.Defs

/-! # Observation points for finite Core calls -/

@[expose] public section
namespace Silmaril.Wasm.Execution.Core.Entry.Invocation

/-- A sufficient test that an inlined call has finished. Skip values and exclude
a direct call, a resolved call, and an active callee frame at the head. This
allows branches and returns even with arbitrary dead code after them. -/
def PastCall : List Admin → Prop
  | [] => True
  | a :: rest =>
      if a.val?.isSome then PastCall rest else
        ¬ a.IsCallRef ∧ match a with
          | .plain (.call _) | .frame .. => False
          | _ => True

end Silmaril.Wasm.Execution.Core.Entry.Invocation
