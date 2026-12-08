module

public import Silmaril.Wasm.V1.SOS.Transport.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Transport
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def coreHost : Silmaril.Wasm.Execution.Core.HostSemantics Unit := fun _ _ _ _ => False

example (n : Nat) : Silmaril.Wasm.Lime1.Execution.Steps noHostCalls
    (initial ({} : Store Unit) n).toLime (final ({} : Store Unit) n).toLime := lime_trace nohost_lime {} n
example : ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec coreHost
    (initial ({} : Store Unit) 0).toLime.toCore d ∧ d.code = [.trap] := by
  obtain ⟨d, hd, _, ho⟩ := core_trace nohost_lime (nohost_core coreHost) 0
  exact ⟨d, hd, ho⟩
example : ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec coreHost
    (initial ({} : Store Unit) 4).toLime.toCore d ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (final ({} : Store Unit) 4).toLime.store.toCore ∧
    d.code = [.trap] := by
  obtain ⟨d, hd, hs, ho⟩ := core_trace nohost_lime (nohost_core coreHost) 4
  exact ⟨d, hd, (core_residual hs).1, ho⟩
example (n : Nat) : ∃ c, Silmaril.Wasm.Execution.Core.Instantiate .spec coreHost
    ({} : Silmaril.Wasm.Lime1.Execution.Store Unit).toCore (TrapStart.sourceModule n).toCore [] c ∧
    Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec coreHost c := by
  obtain ⟨c, _, hi, _, _, _, _, _, hb⟩ := core_instantiation nohost_lime (nohost_core coreHost) n
  rw [module_square] at hi
  exact ⟨c, hi, hb⟩
example (n : Nat) : Behaviour.traps ∈ behavioursOf (noHostCalls : HostSemantics Unit)
    (initial {} n) := source_trap _ {} n
example (n : Nat) : Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec coreHost
    (initial ({} : Store Unit) n).toLime.toCore := core_trap nohost_lime (nohost_core coreHost) n
-- A real source invocation step, not a target-execution assumption.
example : ∃ d, Relation.TransGen (Silmaril.Wasm.Execution.Core.Step .spec coreHost)
    (initial ({} : Store Unit) 0).toLime.toCore d ∧
    CoreRelated (TrapStart.config ({} : Store Unit) 0 (.body 0)) d :=
  step_core nohost_lime (nohost_core coreHost)
    (TrapStart.advance_step noHostCalls {} 0 (p := .invoke) rfl)
    (Silmaril.Wasm.Lime1.Execution.Sim.refl_toCore _ (empty_wf 0))
-- Core invocation is an actual ref/call_ref pair, not a copied native invocation instruction.
example (n : Nat) : (initial ({} : Store Unit) n).toLime.toCore.code =
    [.ref (.func 0), .callRefType (FuncType.toDefType ⟨[], []⟩)] := rfl
example (n : Nat) : (final ({} : Store Unit) n).toLime.code = [.trap] := rfl

-- The general Core theorem's WF domain is substantive, not automatic for raw configurations.
def dangling : Config Unit := ⟨{}, ⟨[], { funcs := [⟨0⟩] }⟩, [.source .nop]⟩
example (c : Silmaril.Wasm.Execution.Core.Config Unit) : ¬ CoreRelated dangling c := by
  intro hs
  have hw := hs.2.2.1
  simp [Silmaril.Wasm.Lime1.Execution.ModWF, dangling, Config.toLime, Store.mapCode] at hw
-- Compatible hosts are not arbitrary unrelated relations.
example : ¬ Runtime.HostSemantics.Compatible Func.toLime
    (fun (_ : Unit) (_ : Store Unit) _ _ => True)
    (noHostCalls : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit) := by
  intro h
  exact h () {} [] .diverged trivial

-- Native fuel limits remain native observations only; no comparison runner is introduced.
example : TrapStart.run 4 8 .invoke = (.done, .fuelLimit) := rfl
example : TrapStart.run 4 9 .invoke = (.done, .trapped) := rfl
example : NopFamily.run 4 8 .invoke = (.done, .returned) := rfl
example : ¬ Diverges (noHostCalls : HostSemantics Unit) (initial {} 4) :=
  TrapStart.no_divergence _ {} 4 .invoke

#print axioms step_lime
#print axioms steps_lime
#print axioms step_core
#print axioms steps_core
#print axioms divergence
#print axioms lime_trace
#print axioms lime_instantiation
#print axioms source_trap
#print axioms empty_wf
#print axioms empty_bounds
#print axioms core_trace
#print axioms core_trap
#print axioms core_residual
#print axioms core_instantiation
#print axioms module_square
#print axioms nohost_lime
#print axioms nohost_core
end Silmaril.Wasm.V1.SOS.Transport
