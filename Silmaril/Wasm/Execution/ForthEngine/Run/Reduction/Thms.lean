module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Budget.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reduction.Paths
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reduction.Progress

/-! # Realizing completed calls and infinite traces in the emitted Core loops -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

open Core Numerics

variable {S T : Type} {call : S → S → Result → Prop} {target : T → T → Result → Prop}
  {ready : S → Prop} {R : S → T → Prop} {k : Nat} {r : Result}

/-- Apply with the representation relation in either orientation. The number of
calls and the entire result are preserved, including on abrupt exits. -/
theorem Executes.simulate {fuel : Option Nat} {s t : S} {u : T} (h : Executes call fuel k s t r)
    (step : ∀ {s t u r}, R s u → call s t r → ∃ v, target u v r ∧ R t v) (repr : R s u) :
    ∃ v, Executes target fuel k u v r ∧ R t v :=
  Proofs.simulate h step repr

/-- Existence of a completing path. Other choices of the callee may diverge. -/
theorem bounded_progress {s : S}
    (next : ∀ s, ready s → ∃ t r, call s t r ∧ (Stops r ∨ (r = status 0 ∧ ready t)))
    (hs : ready s) (fuel : Nat) : ∃ k t r, Executes call (some fuel) k s t r :=
  Proofs.boundedProgress next hs fuel

/-- If no path stops and each continuing state has an answer, there is
one coherent infinite chain of zero replies. -/
theorem drive_progress {s : S}
    (next : ∀ s, ready s → ∃ t r, call s t r ∧ (Stops r ∨ (r = status 0 ∧ ready t)))
    (hs : ready s) : (∃ k t r, Executes call none k s t r) ∨
      InfiniteTrace (fun s t => call s t (status 0)) s :=
  Proofs.driveProgress next hs

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {idx : FuncIdx} {s t : Store H} {fuel : BitVec 32}

/-- Zero fuel needs no callee lookup. -/
theorem run_zero :
    Steps P host (runStart mi idx s 0) ⟨s, Frame.forCall mi [.i32 0] [i32], (status 0).toAdmin⟩ :=
  Proofs.pause

theorem run_steps (h : Executes (StepCall P host mi idx) (some fuel.toNat) k s t r) :
    ∃ f, Steps P host (runStart mi idx s fuel) ⟨t, f, r.toAdmin⟩ :=
  Proofs.runSteps h

theorem drive_steps (h : Executes (StepCall P host mi idx) none k s t r) :
    ∃ f, Steps P host (driveStart mi idx s) ⟨t, f, r.toAdmin⟩ :=
  Proofs.driveSteps h

theorem run_more (nz : fuel ≠ 0) (h : StepCall P host mi idx s t (status 0)) :
    Steps P host (runStart mi idx s fuel) (runStart mi idx t (fuel - 1)) :=
  Proofs.runMore nz h

/-- Each back edge takes at least one Core transition, even if the store never changes. -/
theorem drive_more (h : StepCall P host mi idx s t (status 0)) :
    ∃ c, Step P host (driveStart mi idx s) c ∧ Steps P host c (driveStart mi idx t) :=
  Proofs.driveMore h

theorem drive_forever (h : InfiniteTrace (fun s t => StepCall P host mi idx s t (status 0)) s) :
    Diverges P host (driveStart mi idx s) :=
  Proofs.driveForever h

theorem run_diverges_of_call (nz : fuel ≠ 0) (h : StepDiverges P host mi idx s) :
    Diverges P host (runStart mi idx s fuel) :=
  Proofs.runInside nz h

theorem drive_diverges_of_call (h : StepDiverges P host mi idx s) :
    Diverges P host (driveStart mi idx s) :=
  Proofs.driveInside h

end Silmaril.Wasm.Execution.ForthEngine.Run
