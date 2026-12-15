module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Prepare

/-! # The registered dictionary after Core instantiation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {input : Entry.ModuleInput H} {ready : Entry.Ready H} {n : Nat}

/-- Validation and a bounded, successful allocation characterize preparation.
The declarative segment contains the imported references but is dropped at startup. -/
theorem readyAfter_iff (shape : Shape input.module_ n) :
    Entry.ReadyAfter P host input ready ↔
      (∃ xtE xtI, ModuleOk input.module_ ⟨xtI, xtE⟩ ∧
        List.Forall₂ (ExternAddrOk input.store) input.imports xtI) ∧
      n < 2 ^ 32 ∧ ∃ t,
        allocModule? input.store input.module_ input.imports [] [.null]
          [(ExternAddr.funcs input.imports).map Ref.func] = some (t, ready.instance_) ∧
        ready.store = t.setElem input.store.elems.length [] :=
  Proofs.readyAfter_iff shape

/-- Every actual ready instance has a fresh table of null slots. Both
import order and table address follow from validation and allocation. -/
theorem readyAfter (shape : Shape input.module_ n) (h : Entry.ReadyAfter P host input ready) :
    Rep ready.store ready.instance_ n false ∧ address ready.instance_ = input.store.tables.length ∧
      ready.instance_.funcs.take n = ExternAddr.funcs input.imports :=
  Proofs.readyAfter shape h

end Silmaril.Wasm.Execution.ForthEngine.Register
