module

public import Silmaril.Wasm.V1.SOS.CallerStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallerStart

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open NopFamily (StepsN)

/-- Native administrative inversion: an outer frame cannot exit through a label. -/
theorem pure_frame_label {n l : Nat} {f : Frame} {cont : Expr} {body after : List Admin}
    (h : PureStep [.frame n f [.label l cont body]] after) : False := Proofs.pure_frame_label h

/-- Native label exit preserves the exact result. -/
theorem pure_label_result {n : Nat} {cont : Expr} {after : List Admin} {r : Result}
    (h : PureStep [.label n cont (result r)] after) : after = result r := Proofs.pure_label_result h

/-- Native frame exit preserves the exact result and checks the result arity. -/
theorem pure_frame_result {n : Nat} {f : Frame} {after : List Admin} {r : Result}
    (h : PureStep [.frame n f (result r)] after) :
    (r = .trap ∨ ∃ vs, r = .values vs ∧ vs.length = n) ∧ after = result r := Proofs.pure_frame_result h

theorem valid : Validation.ModuleValid sourceModule := Proofs.valid

theorem imports_iff {H : Type} (s : Store H) (a : FuncAddr) :
    ImportsMatch s sourceModule [.func a] ↔
      ∃ fn, s.funcs[a.value]? = some fn ∧ fn.type = ⟨[], []⟩ := Proofs.imports_iff s a

theorem prepare_exact {H : Type} (s : Store H) (a : FuncAddr) :
    prepare? s sourceModule [.func a] = some (prepared s a) := Proofs.prepare_exact s a

theorem index_resolution {H : Type} (s : Store H) (a : FuncAddr) :
    ((prepared s a).module.funcs[0]?, (prepared s a).module.funcs[1]?, (prepared s a).start) =
      (some a, some ⟨s.funcs.length⟩, [.invoke ⟨s.funcs.length⟩]) := rfl

theorem distinct {H : Type} {s : Store H} {a : FuncAddr} {fn : H}
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) : a.value ≠ s.funcs.length := by
  intro he; simp [he] at hf

theorem imported_lookup {H : Type} (s : Store H) (a : FuncAddr) (fn : H)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    (prepared s a).store.funcs[a.value]? = some (.host ⟨[], []⟩ fn) := Proofs.imported_lookup s a fn hf

theorem defined_lookup {H : Type} (s : Store H) (a : FuncAddr) :
    (prepared s a).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (instanceFor s a) function) := Proofs.defined_lookup s a

/-- Exact native host alternatives through the real label/frame, including divergence self-step. -/
theorem parked_step_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : Config H) :
    Step host (config s a .host) d ↔
      (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ d = config s a (.labelResult t r)) ∨
      (host fn (prepared s a).store [] .diverged ∧ d = config s a .host) :=
  Proofs.parked_step_iff host s a fn hf d

/-- Actual prepared native trace: defined invocation, call, host, label, frame. -/
theorem trace {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (r : Result) (hh : host fn (prepared s a).store [] (.returned t r)) (hr : VoidResult r) :
    StepsN host 5 (config s a .invoke) (config s a (.done t r)) := Proofs.trace host s t a fn hf r hh hr

/-- No host contract assumed: raw non-void returns do not pass the void caller frame. -/
theorem instantiation_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] t module r ↔
      module = instanceFor s a ∧ host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r :=
  Proofs.instantiation_iff host s t a fn hf module r

/-- Stronger pointwise result/postcondition contract; neither determinism nor totality required. -/
theorem post_instantiation_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (hv : ReturnsVoid host fn (prepared s a).store) (Post : Store H → Prop)
    (hp : ReturnsPost host fn (prepared s a).store Post) (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] t module r ↔
      module = instanceFor s a ∧ host fn (prepared s a).store [] (.returned t r) ∧ Post t :=
  Proofs.post_instantiation_iff host s t a fn hf hv Post hp module r

theorem parked_blocked_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    FamilyInversion.Terminal host (config s a .host) ↔
      ∀ out, ¬ host fn (prepared s a).store [] out := Proofs.parked_blocked_iff host s a fn hf

theorem frame_terminal_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (r : Result) : FamilyInversion.Terminal host (config s a (.frameResult t r)) ↔ ¬ VoidResult r :=
  Proofs.frame_terminal_iff host s t a r

theorem divergence_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    Diverges host (config s a .invoke) ↔ host fn (prepared s a).store [] .diverged :=
  Proofs.divergence_iff host s a fn hf

theorem instantiation_diverges_iff {H : Type} (host : HostSemantics H) (s : Store H)
    (a : FuncAddr) (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    InstantiationDiverges host s sourceModule [.func a] ↔ host fn (prepared s a).store [] .diverged :=
  Proofs.instantiation_diverges_iff host s a fn hf

/-- Exhaustive terminal residuals: no response, non-void frame block, or exact native result. -/
theorem raw_terminal_cases {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    {d : Config H} (h : Steps host (config s a .invoke) d) (ht : FamilyInversion.Terminal host d) :
    (d = config s a .host ∧ ∀ out, ¬ host fn (prepared s a).store [] out) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ ¬ VoidResult r ∧
      d = config s a (.frameResult t r)) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r ∧
      d = config s a (.done t r)) := Proofs.raw_terminal_cases host s a fn hf h ht

theorem terminal_cases_of_void {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (hv : ReturnsVoid host fn (prepared s a).store) {d : Config H}
    (h : Steps host (config s a .invoke) d) (ht : FamilyInversion.Terminal host d) :
    (d = config s a .host ∧ ∀ out, ¬ host fn (prepared s a).store [] out) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r ∧
      d = config s a (.done t r)) := Proofs.terminal_cases_of_void host s a fn hf hv h ht

/-- Raw host returns, including unsupported result shapes, are actual reached native paths. -/
theorem unsupported_trace {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (r : Result)
    (hh : host fn (prepared s a).store [] (.returned t r)) :
    StepsN host 4 (config s a .invoke) (config s a (.frameResult t r)) :=
  Proofs.unsupported_trace host s t a fn hf r hh

/-- Exact minimal condition to exclude host-return-induced void-frame blocks at this call. -/
theorem contract_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) : ReturnsVoid host fn (prepared s a).store ↔
    ∀ t r, host fn (prepared s a).store [] (.returned t r) →
      ¬ FamilyInversion.Terminal host (config s a (.frameResult t r)) := Proofs.contract_iff host s a fn

theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (reply : Option (HostOutcome Func H)) (hr : HostStart.ReplyMatches host fn (prepared s a).store reply)
    (fuel : Nat) (p : Phase H) :
    Steps host (config s a p) (config s a (run reply fuel p).1) :=
  Proofs.run_sound host s a fn hf reply hr fuel p
end Silmaril.Wasm.V1.SOS.CallerStart
