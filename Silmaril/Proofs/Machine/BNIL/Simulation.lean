module

public import Silmaril.Proofs.Machine.BNIL.Invocations
public import Silmaril.Proofs.Machine.BNIL.Graph
public import Silmaril.Proofs.Machine.BNIL.Budget

public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan
open VeIRCore (VeIRModule exec decodeWire expectedSnapshot)

variable {p : Program} {layout : MemoryLayout} {calls : List Invocation}
  {cap sourceFuel fuel : Nat} {m : VeIRModule} {result : RunResult} {msg : String}

private theorem setup {c : Config} (lowered : translate c = .ok m) :
    Checked c ∧ assemble c.size c.output "boot" (graph c) = .ok m ∧
    ∃ h, World c h {} [] ∧
      (Exit.jump (boot c) (invokeLabel 0)).eval c.size (fun _ => none) =
        .ok (.jump (invokeLabel 0) h) := by
  obtain ⟨layout, small, calls, program, sites, assembled⟩ := VeIRSound.translate_ok lowered
  obtain ⟨h, booted, world⟩ := boot_sound c small
  refine ⟨⟨layout, small, calls, program, sites⟩, assembled, h, world, ?_⟩
  simp [Exit.eval, booted, bind, Except.bind, pure, Except.pure]

theorem successful_wire (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result)
    (room : result.state.trace.size ≤ cap) :
    ∃ words, (∀ budget ≥ VeIR.fuelBound m calls sourceFuel, exec m budget = .ok words) ∧
      (∀ budget, exec m budget = .ok words ∨
        exec m budget = .error "VeIR instruction budget exhausted") ∧
      decodeWire layout calls cap words =
        .ok (false, result.returns, expectedSnapshot layout result.state.memory, result.state.trace) := by
  let c : Config := ⟨p, layout, calls, cap⟩
  obtain ⟨ok, assembled, h, world, initialized⟩ := setup (c := c) lowered
  obtain ⟨words, path, arity, decoded⟩ := calls_ok ok world (Nat.zero_le _) rfl source room
  have all (budget : Nat) (le : VeIR.fuelBound m calls sourceFuel ≤ budget) :
      exec m budget = .ok words :=
    assemble_exec_bound assembled ok.small (.jump (boot_mem c) initialized path) arity le
  refine ⟨words, all, exec_budget (all _ (Nat.le_refl _)), ?_⟩
  simpa using decoded

theorem trap_wire (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : calls.length * sourceFuel ≤ cap) :
    ∃ words, (∀ budget ≥ VeIR.fuelBound m calls sourceFuel, exec m budget = .ok words) ∧
      (∀ budget, exec m budget = .ok words ∨
        exec m budget = .error "VeIR instruction budget exhausted") ∧
      ∃ returns bytes events, decodeWire layout calls cap words = .ok (true, returns, bytes, events) := by
  let c : Config := ⟨p, layout, calls, cap⟩
  obtain ⟨ok, assembled, h, world, initialized⟩ := setup (c := c) lowered
  obtain ⟨words, path, arity, decoded⟩ := calls_trap ok world rfl source semantic
    (by change 0 + calls.length * sourceFuel ≤ cap; simpa)
  have all (budget : Nat) (le : VeIR.fuelBound m calls sourceFuel ≤ budget) :
      exec m budget = .ok words :=
    assemble_exec_bound assembled ok.small (.jump (boot_mem c) initialized path) arity le
  exact ⟨words, all, exec_budget (all _ (Nat.le_refl _)), decoded⟩

theorem runInvocations_ok (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result)
    (room : result.state.trace.size ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    (exec m fuel >>= decodeWire layout calls cap) =
      .ok (false, result.returns, expectedSnapshot layout result.state.memory, result.state.trace) := by
  obtain ⟨_, run, _, decoded⟩ := successful_wire lowered source room
  rw [run fuel budget]
  exact decoded

theorem runInvocations_trap (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : calls.length * sourceFuel ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    ∃ returns bytes events,
      (exec m fuel >>= decodeWire layout calls cap) = .ok (true, returns, bytes, events) := by
  obtain ⟨_, run, _, decoded⟩ := trap_wire lowered source semantic room
  rw [run fuel budget]
  exact decoded

theorem trace_bound (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result) :
    result.state.trace.size ≤ calls.length * sourceFuel := by
  have valid := (VeIRSound.translate_ok lowered).1
  have growth := (runInvocations_trace valid source).bounded
  change result.state.trace.size ≤ 0 + calls.length * sourceFuel at growth
  simpa using growth

end Silmaril.Proofs.Machine.BNIL.Simulation
