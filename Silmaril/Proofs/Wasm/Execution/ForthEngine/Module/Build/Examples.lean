module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms

/-! Concrete emission and linking with the signed or unsigned Core dictionary. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
open Core Numerics

theorem emits (reg : Bool) : (emit .growing Providers.table reg).isOk := by
  simp only [emit, build, checkConfig, Providers.table_ok]
  cases reg <;> decide +kernel

theorem link {H : Type} (P : Profile) {host : HostSemantics H} (hh : HostOk host)
    {s : Store H} (hs : StoreOk s) (sx : Signedness) (reg : Bool) :
    ∃ bs r, emit .growing Providers.table reg = .ok bs ∧
      Binary.Core.decode? bs = some (engine .growing Providers.table reg none) ∧
      Session.Loaded P host ⟨Providers.store sx s, engine .growing Providers.table reg none,
        (Providers.addresses s.funcs.length).map .func⟩ r ∧
      Providers.Installed sx r.store s.funcs.length ∧
      Allocated (Providers.store sx s) r.store r.instance_ (Providers.addresses s.funcs.length)
        Providers.table (bodies .growing Providers.table reg) (extra 4 reg none) := by
  have ok := emits reg
  cases h : emit .growing Providers.table reg with
  | error err => rw [h] at ok; cases ok
  | ok bs =>
    have hi := Providers.installed sx s
    obtain ⟨r, loaded, al, _⟩ := loaded_exists P hh (Providers.store_ok sx hs)
      (emit_build h) (Providers.resolveAll hi)
    exact ⟨bs, r, rfl, emit_decode h, loaded, Providers.installed_of_prefix hi al.prefixFuncs, al⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
