module

public import Silmaril.Wasm.V1.SOS.FamilyInversion.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FamilyInversion
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.SOS.NopFamily

-- The bound is necessary for every native maximal counted path, not just the runner.
example {H : Type} {host : HostSemantics H} {s : Store H} {k : Nat} {d : Config H}
    (h : StepsN host k (NoStart.initial (prepared s 0)) d) (ht : Terminal host d) :
    k = 3 := (maximal_length h ht).1
example {H : Type} {host : HostSemantics H} {s : Store H} {k : Nat} {d : Config H}
    (h : StepsN host k (NoStart.initial (prepared s 1)) d) (ht : Terminal host d) :
    k = 4 := (maximal_length h ht).1
example {H : Type} {host : HostSemantics H} {s : Store H} {k : Nat} {d : Config H}
    (h : StepsN host k (NoStart.initial (prepared s 5)) d) (ht : Terminal host d) :
    k = 8 := (maximal_length h ht).1
-- Redundant empty context derivations do not add steps or successors.
example {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (config s 5 (.body 5)) (config s 5 (.body 4)) := by
  have h := advance_step host s 5 (p := .body 5) rfl
  simpa [config, values] using Step.context h [] []
-- Prefix inversion removes exactly one nop even with a nop/trap tail.
example {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame} {d : Config H}
    (h : Step host ⟨s, f, [.source .nop, .source .nop, .trap]⟩ d) :
    d = ⟨s, f, [.source .nop, .trap]⟩ := nop_prefix h rfl
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    ¬ Step host (config s n .invoke) (config s n .invoke) := no_stutter host s n .invoke
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) :
    ¬ Instantiation host s (sourceModule n) [] after module .trap := by
  intro h
  have he := ((instantiation_iff host s n after module .trap).mp h).2.2
  cases he
example {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    ¬ Diverges host (NoStart.initial (prepared s n)) := no_divergence host s n .invoke
example : NopFamily.run 5 8 .invoke = (.done, .fuelLimit) := rfl
example : NopFamily.run 5 9 .invoke = (.done, .returned) := rfl

#print axioms nop_prefix
#print axioms framed_nop_prefix
#print axioms step_iff
#print axioms no_stutter
#print axioms terminal_iff
#print axioms counted
#print axioms maximal_length
#print axioms reachable
#print axioms terminal_result
#print axioms no_divergence
#print axioms instantiation_iff
end Silmaril.Wasm.V1.SOS.FamilyInversion
