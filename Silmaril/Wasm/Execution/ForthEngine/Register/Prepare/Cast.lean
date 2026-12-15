module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Cast

/-! # Provider binding and cast at the declared import type -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {input : Entry.ModuleInput H} {ready : Entry.Ready H} {n i : Nat} {im : Import} {ty : TypeIdx}

/-- Validation links the slot to an existing provider and allows Core
function subtyping. At any subsequent store retaining this binding, the
reference passes the cast for the declared type. Table contents and
provider effects are separate obligations. -/
theorem readyAfter_cast (shape : Shape input.module_ n) (h : Entry.ReadyAfter P host input ready)
    (imported : input.module_.imports[i]? = some im) (expected : im.type = .func ty) :
    ∃ a fi, input.imports[i]? = some (.func a) ∧ ready.instance_.funcs[i]? = some a ∧
      input.store.funcs[a]? = some fi ∧ ready.store.funcs[a]? = some fi ∧
      ∀ (t : Store H), t.funcs[a]? = some fi →
        RefOk t (.func a) (ready.instance_.instRef ⟨true, .typeIdx ty⟩) :=
  Proofs.readyAfter_cast shape h imported expected

end Silmaril.Wasm.Execution.ForthEngine.Register
