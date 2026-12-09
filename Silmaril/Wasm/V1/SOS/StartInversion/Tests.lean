module

public import Silmaril.Wasm.V1.SOS.StartInversion.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.StartInversion
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

-- Redundant contextual reductions are derivable, but have exactly the same successor.
example {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (NopStart.state s 0) (NopStart.state s 1) := by
  simpa [values, NopStart.state, NoStart.initial] using Step.context (NopStart.invoke_step host s) [] []
example {H : Type} (host : HostSemantics H) (s : Store H) (d : Config H)
    (h : Step host (NopStart.state s 1) d) : d = NopStart.state s 2 :=
  (step_iff host s (i := 1) (by decide) d).mp h
example {H : Type} (host : HostSemantics H) (s : Store H) (d : Config H)
    (h : Step host (NopStart.state s 2) d) : d = NopStart.state s 3 :=
  (step_iff host s (i := 2) (by decide) d).mp h
example {H : Type} (host : HostSemantics H) (s : Store H) :
    ¬ Step host (NopStart.state s 0) (NopStart.state s 0) := no_stutter host s (by decide)
example {H : Type} (host : HostSemantics H) (s : Store H) (after : Store H) (f : Frame) :
    ¬ Steps host (NopStart.state s 0) ⟨after, f, [.trap]⟩ := by
  intro h
  have he := (terminal_result (r := .trap) h).2.2
  cases he
example {H : Type} (host : HostSemantics H) (s : Store H) (after : Store H)
    (module : ModuleInst) :
    ¬ Instantiation host s NopStart.sourceModule [] after module .trap := by
  intro h
  have he := ((instantiation_iff host s after module .trap).mp h).2.2
  cases he
example {H : Type} (host : HostSemantics H) (s : Store H) :
    ¬ Diverges host (NoStart.initial (NopStart.prepared s)) := no_divergence host s

#print axioms invoke_successor
#print axioms nop_successor
#print axioms label_nop_successor
#print axioms label_empty_successor
#print axioms step_iff
#print axioms terminal_no_step
#print axioms no_stutter
#print axioms reachable
#print axioms terminal_result
#print axioms no_divergence
#print axioms instantiation_iff
end Silmaril.Wasm.V1.SOS.StartInversion
