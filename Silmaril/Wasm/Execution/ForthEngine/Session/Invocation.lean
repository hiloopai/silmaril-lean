module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Invocation

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session

open Core
variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {mi : ModuleInst} {s t : Store H} {q : Request} {a : Nat} {r : Reply}

/-- A finished activation restores the empty caller frame even when the
callee traps or throws. This also holds at nondeterministic profiles. -/
theorem Call.canonical_iff (ok : Admitted mi s q a) :
    Call P host mi s q t r ↔ ∃ res,
      Entry.Finishes P host (Core.invoke s a q.args) ⟨t, {}, res.toAdmin⟩ res ∧ r = .done res :=
  Proofs.canonical_iff ok

end Silmaril.Wasm.Execution.ForthEngine.Session
