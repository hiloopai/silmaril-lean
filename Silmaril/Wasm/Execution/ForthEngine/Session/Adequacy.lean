module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Exec

/-! # Checked startup and finite Core session adequacy -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H : Type} {mi : ModuleInst} {s t : Store H} {o : GrowOracle}
  {q : Request} {a n k : Nat} {r : Reply} {qs : List Request} {rs : List Reply}
  {P : Profile} {host : HostSemantics H}

theorem Loaded.of_start {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (hs : StoreOk input.store) (h : ForthFunctions.start? o n input = some ready) :
    Loaded (profile o) noHost input ready :=
  Proofs.loaded_of_start hs h

theorem address?_iff (hs : StoreOk s) : address? mi s q = some a ↔ Admitted mi s q a :=
  Proofs.address_iff hs

/-- Includes traps and throws. Store extension preserves allocated addresses
and typing. Mutable parts of the store may have changed. -/
theorem Call.preserves (hh : HostOk host) (hs : StoreOk s) (h : Call P host mi s q t r) :
    StoreOk t ∧ Extend s t :=
  Proofs.preserves hh hs h

theorem Call.preserves_noHost (hs : StoreOk s) (h : Call P noHost mi s q t r) :
    StoreOk t ∧ Extend s t :=
  Proofs.preserves_noHost hs h

theorem Run.preserves_noHost (hs : StoreOk s) (h : Run (Call P noHost mi) s qs t rs) :
    StoreOk t ∧ Extend s t :=
  Proofs.run_preserves_noHost hs h

theorem call?_mono (h : call? o n mi s q = some (t, r)) (le : n ≤ k) :
    call? o k mi s q = some (t, r) :=
  Proofs.call_mono h le

theorem call_iff (hs : StoreOk s) :
    Call (profile o) noHost mi s q t r ↔ ∃ fuel, call? o fuel mi s q = some (t, r) :=
  ⟨Proofs.call_complete hs, fun ⟨_, h⟩ => Proofs.call_sound hs h⟩

theorem run?_mono (h : run? o n mi s qs = some (t, rs)) (le : n ≤ k) :
    run? o k mi s qs = some (t, rs) :=
  Proofs.run_mono h le

/-- Exactly the finite sessions of the host-free Core profile, with one
sufficient per-invocation fuel for the whole finite list. -/
theorem run_iff (hs : StoreOk s) :
    Run (Call (profile o) noHost mi) s qs t rs ↔
      ∃ fuel, run? o fuel mi s qs = some (t, rs) :=
  ⟨Proofs.run_complete hs, fun ⟨_, h⟩ => Proofs.run_sound hs h⟩

theorem trace?_sound {input : Entry.ModuleInput H} (hs : StoreOk input.store)
    (h : trace? o n k input qs = some rs) :
    ∃ ready t, Loaded (profile o) noHost input ready ∧
      Run (Call (profile o) noHost ready.instance_) ready.store qs t rs :=
  Proofs.trace_sound hs h

end Silmaril.Wasm.Execution.ForthEngine.Session
