module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Invoke.Providers

/-! # Arithmetic dictionaries satisfy the resident invocation contract -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {vm mi : ModuleInst} {sx : Signedness} {w : Providers.Word} {a base i : Nat}
  {xs : List Cell} {dest : Config H} {raw : Result} {d : Words.Descriptor}

/-- Top-first arguments. Every finite outcome is the specified value list
or trap, even for a nondeterministic profile or a store with host functions. -/
theorem provider_finishes_iff (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (len : xs.length = w.signature.inputs) :
    Entry.Finishes P host (invoke s a (Words.operands xs)) dest raw ↔
      dest = ⟨s, {}, raw.toAdmin⟩ ∧ w.spec? sx xs.reverse = some raw :=
  Proofs.provider_finishes_iff hw len

/-- Reusable at every arity-correct input, with no restrictions on the
calling module or the other resources of the store. -/
theorem provider_contract (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (vm : ModuleInst) : Contract P host s vm a w.signature :=
  Proofs.provider_contract hw vm

theorem providers_contract (h : Providers.Installed sx s base)
    (prefix_ : Providers.addresses base <+: vm.funcs) (hd : Providers.table[i]? = some d)
    (ha : vm.funcs[i]? = some a) : Contract P host s vm a d.sig :=
  Proofs.providers_contract h prefix_ hd ha

/-- A reservation may replace the private memory before the call. That
cannot invalidate the function lookups needed by the provider contract. -/
theorem providers_conform {ma : Nat} {mem : MemInst} {im : Image} {b : Bounds} {ready : Bool}
    (h : Providers.Installed sx s base) (prefix_ : Providers.addresses base <+: f.module.funcs) :
    Builtin.Conforms P host s f ma mem im b Providers.table ready :=
  Proofs.providers_conform h prefix_

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke
