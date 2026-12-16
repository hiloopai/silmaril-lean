module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Slicing.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Slicing

/-! # Resuming finite Core invocations only after a pause -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run
open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {ready : Store H → Prop}
variable {mi : ModuleInst} {idx : FuncIdx} {addr a d : Nat} {s t : Store H} {r : Result}
variable {n m fuel : BitVec 32}

theorem RunAt.invoke_iff (installed : RunAt mi idx a s)
    (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    InvokedWithFuel P host a n s t r ↔ ∃ k, Executes (Invoked P host addr) (some n.toNat) k s t r :=
  Proofs.runAt ok installed hs

theorem DriveAt.invoke_iff (installed : DriveAt mi idx d s)
    (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    Invoked P host d s t r ↔ ∃ k, Executes (Invoked P host addr) none k s t r := by
  obtain ⟨_, _, lookup, rfl, code, sig⟩ := installed
  exact drive_invoke_iff ok hs lookup code sig

theorem run_paused_ready (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (installed : RunAt mi idx a s) (h : InvokedWithFuel P host a n s t (status 0)) : ready t := by
  obtain ⟨_, run⟩ := (installed.invoke_iff ok hs).mp h
  exact Proofs.pausedReady ok run hs rfl

/-- The combined unsigned fuel must fit in i32. A nonzero status, trap or throw
ends the first slice immediately. Only a pause passes its store to the next slice. -/
theorem run_slice_iff (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (installed : ∀ u, ready u → RunAt mi idx a u)
    (budget : fuel.toNat = n.toNat + m.toNat) :
    InvokedWithFuel P host a fuel s t r ↔
      (InvokedWithFuel P host a n s t r ∧ Stops r) ∨
      ∃ u, InvokedWithFuel P host a n s u (status 0) ∧ InvokedWithFuel P host a m u t r := by
  rw [(installed s hs).invoke_iff ok hs, budget]
  exact Proofs.slice ok hs (installed s hs) (some m.toNat) (fun u hu => (installed u hu).invoke_iff ok hu)

/-- A finite drive outcome can be split at any fuel boundary. The bounded
wrapper is needed only in the starting store. -/
theorem drive_slice_iff (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (first : RunAt mi idx a s) (installed : ∀ u, ready u → DriveAt mi idx d u) (n : BitVec 32) :
    Invoked P host d s t r ↔
      (InvokedWithFuel P host a n s t r ∧ Stops r) ∨
      ∃ u, InvokedWithFuel P host a n s u (status 0) ∧ Invoked P host d u t r := by
  rw [(installed s hs).invoke_iff ok hs]
  exact Proofs.slice ok hs first none (fun u hu => (installed u hu).invoke_iff ok hu)

/-- Calling `run(n)` until its first nonzero or abrupt reply has exactly
the finite outcomes of `drive`, for any positive slice size. The number
of slices and the total number of step calls need not fit in i32. -/
theorem drive_chunks_iff (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (run : ∀ u, ready u → RunAt mi idx a u) (drive : DriveAt mi idx d s) (hn : n ≠ 0) :
    Invoked P host d s t r ↔ ∃ j, Executes (InvokedWithFuel P host a n) none j s t r :=
  (drive.invoke_iff ok hs).trans (Proofs.chunks ok run hs hn)

/-! ## Progress when step can answer at every ready store -/

/-- There is a completing path for each budget. -/
theorem RunAt.progress (installed : RunAt mi idx a s) (ok : StepOK P host mi idx addr ready)
    (hs : ready s) (next : ∀ u, ready u → ∃ t r, Invoked P host addr u t r) :
    ∃ t r, InvokedWithFuel P host a n s t r :=
  Proofs.runProgress ok installed hs next

/-- The possibilities can coexist with a nondeterministic host. -/
theorem DriveAt.progress (installed : DriveAt mi idx d s) (ok : StepOK P host mi idx addr ready)
    (hs : ready s) (next : ∀ u, ready u → ∃ t r, Invoked P host addr u t r) :
    (∃ t r, Invoked P host d s t r ∧ Stops r) ∨ Diverges P host (invoke s d []) :=
  Proofs.unlimitedProgress ok installed hs next

end Silmaril.Wasm.Execution.ForthEngine.Run
