module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms

import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Examples

/-! # Concrete emission and linking with the signed or unsigned Core dictionary. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Examples
open Core Numerics

/-- Kernel reduction checks validation and encoding in both modes. -/
theorem emits (reg : Bool) : (emit .growing Providers.table reg).isOk := Proofs.emits reg

/-- Append the real provider and engine to an arbitrary typed store. The
provider remains installed at its original addresses after preparation. -/
theorem link {H : Type} (P : Profile) {host : HostSemantics H} (hh : HostOk host)
    {s : Store H} (hs : StoreOk s) (sx : Signedness) (reg : Bool) :
    ∃ bs r, emit .growing Providers.table reg = .ok bs ∧
      Binary.Core.decode? bs = some (engine .growing Providers.table reg none) ∧
      Session.Loaded P host ⟨Providers.store sx s, engine .growing Providers.table reg none,
        (Providers.addresses s.funcs.length).map .func⟩ r ∧
      Providers.Installed sx r.store s.funcs.length ∧
      Allocated (Providers.store sx s) r.store r.instance_ (Providers.addresses s.funcs.length)
        Providers.table (bodies .growing Providers.table reg) (extra 4 reg none) :=
  Proofs.link P hh hs sx reg

/-! These invalid parameters must be rejected before lowering to finite widths. -/

example : (build .growing [] false (some 0)).isOk = false := by decide
example : (build .growing [] true (some (2^64 + 1))).isOk = false := by decide
example : (build ⟨maxSlots + 1, 0, 0⟩).isOk = false := by decide
example : (checkConfig .growing [] false (some 65536)).isOk := by decide

example : (build .growing [⟨"", "math", "foo", ⟨1, 0⟩⟩]).isOk = false := by decide +kernel

end Silmaril.Wasm.Execution.ForthEngine.Module.Examples
