module

public import Silmaril.Wasm.V1.SOS.StartInversion.Defs
import Silmaril.Proofs.Wasm.V1.SOS.StartInversion

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.StartInversion
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- Reusable singleton defined-call inversion, exact store/frame/code and no host assumption. -/
theorem invoke_successor {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) {a : FuncAddr} {ft : FuncType} {module : ModuleInst} {fn : Func}
    (hc : c.code = [.invoke a])
    (hf : c.store.funcs[a.value]? = some (.wasm ft module fn)) :
    d = ⟨c.store, c.frame, [.frame ft.results.length ⟨fn.locals.map Value.zero, module⟩
      [.label ft.results.length [] (expression fn.body)]]⟩ := Proofs.invoke h hc hf

theorem nop_successor {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (hc : c.code = [.source .nop]) :
    d = ⟨c.store, c.frame, []⟩ := Proofs.nop h hc

theorem label_nop_successor {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {n : Nat} {cont : Expr} {d : Config H}
    (h : Step host ⟨s, f, [.label n cont [.source .nop]]⟩ d) :
    d = ⟨s, f, [.label n cont []]⟩ := Proofs.label_nop h

theorem label_empty_successor {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {n : Nat} {cont : Expr} {d : Config H}
    (h : Step host ⟨s, f, [.label n cont []]⟩ d) : d = ⟨s, f, []⟩ := Proofs.label_empty h

/-- Exact successors at the genuine prepared stages. No assumed outcome or trace. -/
theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) {i : Nat}
    (hi : i < 4) (d : Config H) :
    Step host (NopStart.state s i) d ↔ d = NopStart.state s (i + 1) := Proofs.step_iff host s hi d

theorem terminal_no_step {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H} :
    ¬ Step host (NopStart.state s 4) d := Proofs.stage4

theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) {i : Nat}
    (hi : i ≤ 4) : ¬ Step host (NopStart.state s i) (NopStart.state s i) :=
  Proofs.no_stutter host s hi

theorem reachable {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Steps host (NopStart.state s 0) d) : ∃ i ≤ 4, d = NopStart.state s i := Proofs.reachable h

/-- Every finite result has the exact prepared store, outer frame and void value result. -/
theorem terminal_result {H : Type} {host : HostSemantics H} {s after : Store H}
    {f : Frame} {r : Result} (h : Steps host (NopStart.state s 0) ⟨after, f, result r⟩) :
    after = (NopStart.prepared s).store ∧ f = NopStart.outer s ∧ r = .values [] :=
  Proofs.terminal_result h

/-- Excludes actual infinite native traces, not inferred from finite fuel exhaustion. -/
theorem no_divergence {H : Type} (host : HostSemantics H) (s : Store H) :
    ¬ Diverges host (NopStart.state s 0) := Proofs.no_divergence host s

theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s NopStart.sourceModule [] after module r ↔
      after = (NopStart.prepared s).store ∧ module = (NopStart.prepared s).module ∧
        r = .values [] := Proofs.instantiation_iff host s after module r
end Silmaril.Wasm.V1.SOS.StartInversion
