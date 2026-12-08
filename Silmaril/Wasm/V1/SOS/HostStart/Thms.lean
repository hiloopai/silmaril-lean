module

public import Silmaril.Wasm.V1.SOS.HostStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.HostStart

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem valid : Validation.ModuleValid sourceModule := Proofs.valid

/-- Exact import typing/address resolution. Import names are metadata, not an environment lookup. -/
theorem imports_iff {H : Type} (s : Store H) (a : FuncAddr) :
    ImportsMatch s sourceModule [.func a] ↔
      ∃ fn, s.funcs[a.value]? = some fn ∧ fn.type = ⟨[], []⟩ := Proofs.imports_iff s a

/-- Real preparation allocates nothing; all store fields and frontiers are unchanged. -/
theorem prepare_exact {H : Type} (s : Store H) (a : FuncAddr) :
    prepare? s sourceModule [.func a] = some (prepared s a) := Proofs.prepare_exact s a

theorem allocation_exact {H : Type} (s : Store H) (a : FuncAddr) :
    allocate? s sourceModule [.func a] = some (s, instanceFor a) := Proofs.allocation_exact s a

theorem finished_no_step {H : Type} {host : HostSemantics H} {s : Store H}
    {a : FuncAddr} {r : Result} {d : Config H} : ¬ Step host (finished s a r) d :=
  Proofs.finished_no_step

/-- Arbitrary host relation, including divergence self-steps and multiple returned outcomes. -/
theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : Config H) :
    Step host (initial s a) d ↔
      (∃ after r, host fn s [] (.returned after r) ∧ d = finished after a r) ∨
      (host fn s [] .diverged ∧ d = initial s a) := Proofs.step_iff host s a fn hf d

theorem returned_trace {H : Type} (host : HostSemantics H) (s after : Store H)
    (a : FuncAddr) (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (r : Result) (hr : host fn s [] (.returned after r)) :
    NopFamily.StepsN host 1 (initial s a) (finished after a r) :=
  Proofs.returned_trace host s after a fn hf r hr

/-- Divergence and return may coexist; finite maximal lengths then need not be unique. -/
theorem delayed_trace {H : Type} (host : HostSemantics H) (s after : Store H)
    (a : FuncAddr) (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (r : Result) (hr : host fn s [] (.returned after r)) (hd : host fn s [] .diverged)
    (k : Nat) : NopFamily.StepsN host (k+1) (initial s a) (finished after a r) :=
  Proofs.delayed_trace host s after a fn hf r hr hd k

theorem result_iff {H : Type} (host : HostSemantics H) (s after : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (r : Result) :
    Steps host (initial s a) (finished after a r) ↔ host fn s [] (.returned after r) :=
  Proofs.result_iff host s after a fn hf r

/-- Exact reached host store retained. No implicit host typing/extension/totality assumptions. -/
theorem instantiation_iff {H : Type} (host : HostSemantics H) (s after : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] after module r ↔
      module = instanceFor a ∧ host fn s [] (.returned after r) :=
  Proofs.instantiation_iff host s after a fn hf module r

theorem divergence_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    Diverges host (initial s a) ↔ host fn s [] .diverged := Proofs.divergence_iff host s a fn hf

/-- No response is blocked invocation, neither trap nor infinite execution. -/
theorem blocked_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    FamilyInversion.Terminal host (initial s a) ↔ ∀ out, ¬ host fn s [] out :=
  Proofs.blocked_iff host s a fn hf

theorem instantiation_diverges_iff {H : Type} (host : HostSemantics H) (s : Store H)
    (a : FuncAddr) (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    InstantiationDiverges host s sourceModule [.func a] ↔ host fn s [] .diverged :=
  Proofs.instantiation_diverges_iff host s a fn hf

theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (reply : Option (HostOutcome Func H)) (hr : ReplyMatches host fn s reply)
    (fuel : Nat) (p : Phase H) :
    Steps host (phaseConfig s a p) (phaseConfig s a (run reply fuel p).1) :=
  Proofs.run_sound host s a fn hf reply hr fuel p
end Silmaril.Wasm.V1.SOS.HostStart
