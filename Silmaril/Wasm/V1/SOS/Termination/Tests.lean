module

public import Silmaril.Wasm.V1.SOS.Termination.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination
open Silmaril.Wasm.Execution.Core

example : behavioursOf .spec Reflection.targetHost (Reflection.entry Unit 0) = {Behaviour.traps} :=
  behaviours_eq Unit 0
example : behavioursOf .spec Reflection.targetHost (Reflection.entry Unit 4) = {Behaviour.traps} :=
  behaviours_eq Unit 4
example : ¬ Diverges .spec Reflection.targetHost (Reflection.entry Unit 4) := entry_no_divergence Unit 4
example : (Behaviour.diverges : Behaviour Val) ∉
    behavioursOf .spec Reflection.targetHost (Reflection.entry Unit 4) := by
  rw [behaviour_iff]; simp
example (vs : List Val) : (Behaviour.returns vs) ∉
    behavioursOf .spec Reflection.targetHost (Reflection.entry Unit 0) := by
  rw [behaviour_iff]; simp
example (a : Nat) : (Behaviour.throws a : Behaviour Val) ∉
    behavioursOf .spec Reflection.targetHost (Reflection.entry Unit 4) := by
  rw [behaviour_iff]; simp

-- The mapped administrative ref.func-address/callRefType pair really enters the allocated closure.
example : Step .spec Reflection.targetHost (config Unit 4 .invoke) (config Unit 4 (.body 4)) := by
  apply Step.callRefFunc (vs := [])
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (TrapStart.instanceFor ({} : V1.Execution.Store Unit)) (TrapStart.function 4).toLime))
    (code := (TrapStart.function 4).toLime.toCore)
    (ps := .nil) (rs := .nil)
  · trivial
  · rfl
  · exact Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)
  · rfl
  · rfl

-- Real nested native Core steps, including nonempty ctxt-instrs suffix.
example : Step .spec Reflection.targetHost (config Unit 4 (.body 4)) (config Unit 4 (.body 3)) := by
  apply Step.ctxtFrame
  apply Step.ctxtLabel
  exact Step.ctxtInstrs (vs := []) (is := [.plain .nop])
    (rest := List.replicate 3 (.plain .nop) ++ [.plain .unreachable]) (.parametric .nop) (.inr (by simp))
example : Step .spec Reflection.targetHost (config Unit 0 (.body 0)) (config Unit 0 .labelTrap) :=
  .ctxtFrame (.ctxtLabel (.parametric .unreachable))
example : Step .spec Reflection.targetHost (config Unit 4 .labelTrap) (config Unit 4 .frameTrap) :=
  .ctxtFrame .trapLabel
example : Step .spec Reflection.targetHost (config Unit 4 .frameTrap) (config Unit 4 .done) := .trapFrame
example : ¬ Step .spec Reflection.targetHost (config Unit 4 .done) (config Unit 4 .done) :=
  Silmaril.Wasm.SingleThreaded.Det.not_step_trap

-- Quantifies over arbitrary actual reachable executions, not only the chosen forward trace.
example {c d : Config Unit}
    (hr : Steps .spec Reflection.targetHost (Reflection.entry Unit 4) c)
    (hs : Step .spec Reflection.targetHost c d) :
    ∃ p q, c = config Unit 4 p ∧ d = config Unit 4 q ∧ rank 4 q < rank 4 p := by
  obtain ⟨p, rfl, _⟩ := reachable hr
  obtain ⟨q, hq, hd⟩ := descent hs
  exact ⟨p, q, rfl, hq, hd⟩

-- Source prepared instantiation and actual target Instantiate/Steps are retained separately.
example : V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls
    ({} : V1.Execution.Store Unit) (TrapStart.sourceModule 4) []
    (TrapStart.prepared ({} : V1.Execution.Store Unit) 4).store
    (TrapStart.prepared ({} : V1.Execution.Store Unit) 4).module .trap := by
  apply (Reflection.native_result_iff Unit 4 .trap).mp
  exact Reflection.trap_run Unit 4
example (n : Nat) : ∃ c d : Config Unit,
    Instantiate .spec Reflection.targetHost {} (TrapStart.sourceModule n).toLime.toCore [] c ∧
    Steps .spec Reflection.targetHost c d ∧ d.code = [.trap] := by
  obtain ⟨c, d, hi, hs, ho, _⟩ := Transport.core_instantiation Transport.nohost_lime
    (Transport.nohost_core Reflection.targetHost) n
  exact ⟨c, d, hi, hs, ho⟩

-- noHost does not globally forbid divergence: an unrelated actual loop really diverges.
example : Diverges .spec Reflection.targetHost
    (loopBr0 ({} : Store Unit) ⟨[], {}⟩ .empty) := by
  apply loopBr0_diverges (t₂ := [])
  rfl

#print axioms invoke_successor
#print axioms body_zero
#print axioms body_succ
#print axioms label_trap
#print axioms frame_trap
#print axioms descent
#print axioms reachable
#print axioms no_divergence
#print axioms entry_no_divergence
#print axioms behaviour_iff
#print axioms behaviours_eq
end Silmaril.Wasm.V1.SOS.Termination
