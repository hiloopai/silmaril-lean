module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Poll
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Fuel

/-! # Every loop back edge accounts for a completed zero-status invocation -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {ready : Store H → Prop}
  {s t : Store H}

abbrev driveFrame (mi : ModuleInst) (_ : Unit) := Frame.forCall mi [] [i32]
abbrev unlimited (_ : Unit) : Option Nat := none
abbrev limited (x : BitVec 32) := some x.toNat

theorem readyNext (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (hc : Invoked P host addr s t (status 0)) : ready t :=
  (ok.result hs hc).elim (fun h => (h.ne_zero rfl).elim) And.right

theorem driveTrip (ok : StepOK P host mi idx addr ready) :
    Unrolls P host (driveFrame mi) unlimited (Invoked P host addr) ready (poll idx ⟨0⟩ ⟨0⟩) := by
  rintro _ s ⟨t, g, is⟩ next hs run hx
  rcases poll_inv ok hs rfl (by exact Nat.zero_lt_one) hx run with ⟨r, hr, stop, rfl⟩ | ⟨hc, rfl, rest, rfl⟩
  · exact .inl ⟨1, r, .stop (fuel := none) hr stop, hx.of_result⟩
  · exact .inr ⟨(), rfl, hc, readyNext ok hs hc, rfl, branchOut hx⟩

theorem runTrip (ok : StepOK P host mi idx addr ready) :
    Unrolls P host (fuelFrame mi) limited (Invoked P host addr) ready (trip idx) := by
  rintro x s ⟨t, g, is⟩ next hs run hx
  obtain ⟨arm, path, inner⟩ := fuelFinite run hx
  change LabelExit 1 [] arm is at inner
  change LabelExit 0 (runBody idx) is next at hx
  by_cases hz : x = 0
  · subst x
    obtain ⟨rfl, _, rfl⟩ := Config.mk.inj (fromStuck (fun _ => Step.result_stuck (status 0)) path)
    obtain rfl := inner.of_result (r := status 0)
    exact .inl ⟨0, status 0, .pause, hx.of_result⟩
  rw [chosen, ite_eq_right hz] at path
  have hp := liveFinite path (labelExit_stuck inner)
  have budget : limited x = (limited (x - 1)).map Nat.succ := congrArg some (fuel_pred hz)
  rcases poll_inv ok hs rfl (by exact Nat.lt_succ_self 1) inner hp with ⟨r, hr, stop, rfl⟩ | ⟨hc, hg, rest, rfl⟩
  · obtain rfl := inner.of_result
    exact .inl ⟨1, r, budget.symm ▸ Executes.stop (fuel := limited (x - 1)) hr stop, hx.of_result⟩
  · have hi : is = [.plain (.br ⟨0⟩)] := branchOut inner
    subst is
    exact .inr ⟨x - 1, budget, hc, readyNext ok hs hc, hg, branchOut hx⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
