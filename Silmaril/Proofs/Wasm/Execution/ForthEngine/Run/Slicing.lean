module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Slicing.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Thms

/-! # Lifting call-counted budget splitting to Core invocations -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {ready : Store H → Prop}
variable {mi : ModuleInst} {idx : FuncIdx} {a addr : Nat} {s t : Store H} {r : Result}
variable {n : BitVec 32} (ok : StepOK P host mi idx addr ready)
include ok

theorem runAt (installed : RunAt mi idx a s) (hs : ready s) :
    InvokedWithFuel P host a n s t r ↔ ∃ k, Executes (Invoked P host addr) (some n.toNat) k s t r := by
  obtain ⟨_, _, lookup, rfl, code, sig⟩ := installed
  exact run_invoke_iff ok hs lookup code sig

theorem pausedReady {budget : Option Nat} {k : Nat}
    (h : Executes (Invoked P host addr) budget k s t r) (hs : ready s) (hz : r = status 0) :
    ready t := by
  induction h with
  | pause => exact hs
  | stop _ done => exact (done.ne_zero hz).elim
  | more zero _ ih => exact ih (ok.next hs zero) hz

/-- Only a pause needs the suffix specification. Its output store is ready. -/
theorem slice (hs : ready s) (installed : RunAt mi idx a s)
    (fuel : Option Nat) {finish : Store H → Prop}
    (suffix : ∀ u, ready u → (finish u ↔ ∃ j, Executes (Invoked P host addr) fuel j u t r)) :
    (∃ k, Executes (Invoked P host addr) (fuel.map (n.toNat + ·)) k s t r) ↔
      (InvokedWithFuel P host a n s t r ∧ Stops r) ∨
      ∃ u, InvokedWithFuel P host a n s u (status 0) ∧ finish u := by
  constructor
  · rintro ⟨k, h⟩
    rcases (Executes.split_iff n.toNat fuel).mp h with ⟨first, done⟩ | ⟨u, j, first, last, _⟩
    · exact .inl ⟨(runAt ok installed hs).mpr ⟨k, first⟩, done⟩
    · exact .inr ⟨u, (runAt ok installed hs).mpr ⟨_, first⟩,
        (suffix u (pausedReady ok first hs rfl)).mpr ⟨j, last⟩⟩
  · rintro (⟨first, done⟩ | ⟨u, first, last⟩)
    · obtain ⟨k, h⟩ := (runAt ok installed hs).mp first
      exact ⟨k, (Executes.split_iff n.toNat fuel).mpr (.inl ⟨h, done⟩)⟩
    · obtain ⟨k, h⟩ := (runAt ok installed hs).mp first
      obtain ⟨j, hj⟩ := (suffix u (pausedReady ok h hs rfl)).mp last
      exact ⟨k + j, h.resume hj⟩

/-- The remaining number of single calls decreases across each pause,
even if the whole execution needs more than one i32 budget. -/
private theorem chunk {k : Nat} (first : ∀ u, ready u → RunAt mi idx a u)
    (hn : n ≠ 0) (hs : ready s) (h : Executes (Invoked P host addr) none k s t r) :
    ∃ j, Executes (InvokedWithFuel P host a n) none j s t r := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rcases (Executes.split_iff n.toNat none).mp h with ⟨done, stop⟩ | ⟨u, l, pause, rest, eq⟩
    · exact ⟨1, .stop (fuel := none) ((runAt ok (first s hs) hs).mpr ⟨_, done⟩) stop⟩
    have hp := fuel_pred hn
    obtain ⟨j, tail⟩ := ih l (by omega) (pausedReady ok pause hs rfl) rest
    exact ⟨j + 1, .more ((runAt ok (first s hs) hs).mpr ⟨_, pause⟩) tail⟩

private theorem flatten {j : Nat} (first : ∀ u, ready u → RunAt mi idx a u) (hs : ready s)
    (h : Executes (InvokedWithFuel P host a n) none j s t r) :
    ∃ k, Executes (Invoked P host addr) none k s t r := by
  generalize eq : none = b at h
  induction h with
  | pause => cases eq
  | stop h stop =>
    rw [← eq]
    obtain ⟨k, done⟩ := (runAt ok (first _ hs) hs).mp h
    exact ⟨k, Executes.unbounded_iff.mpr ⟨_, done, stop⟩⟩
  | @more fuel _ _ _ _ _ h _ ih =>
    cases fuel <;> cases eq
    obtain ⟨k, start⟩ := (runAt ok (first _ hs) hs).mp h
    obtain ⟨l, tail⟩ := ih (pausedReady ok start hs rfl) rfl
    exact ⟨k + l, start.resume tail⟩

theorem chunks (first : ∀ u, ready u → RunAt mi idx a u) (hs : ready s) (hn : n ≠ 0) :
    (∃ k, Executes (Invoked P host addr) none k s t r) ↔
      ∃ j, Executes (InvokedWithFuel P host a n) none j s t r :=
  ⟨fun ⟨_, h⟩ => chunk ok first hn hs h, fun ⟨_, h⟩ => flatten ok first hs h⟩

private theorem answers (next : ∀ u, ready u → ∃ t r, Invoked P host addr u t r)
    (u : Store H) (hu : ready u) :
    ∃ t r, Invoked P host addr u t r ∧ (Stops r ∨ (r = status 0 ∧ ready t)) := by
  obtain ⟨t, r, h⟩ := next u hu
  exact ⟨t, r, h, ok.result hu h⟩

theorem runProgress (installed : RunAt mi idx a s) (hs : ready s)
    (next : ∀ u, ready u → ∃ t r, Invoked P host addr u t r) :
    ∃ t r, InvokedWithFuel P host a n s t r := by
  obtain ⟨k, t, r, hr⟩ := bounded_progress (answers ok next) hs n.toNat
  exact ⟨t, r, (runAt ok installed hs).mpr ⟨k, hr⟩⟩

theorem unlimitedProgress (installed : DriveAt mi idx a s) (hs : ready s)
    (next : ∀ u, ready u → ∃ t r, Invoked P host addr u t r) :
    (∃ t r, Invoked P host a s t r ∧ Stops r) ∨ Diverges P host (invoke s a []) := by
  obtain ⟨_, _, lookup, rfl, code, sig⟩ := installed
  rcases drive_progress (answers ok next) hs with ⟨k, t, r, hr⟩ | forever
  · exact .inl ⟨t, r, (drive_invoke_iff ok hs lookup code sig).mpr ⟨k, hr⟩, hr.stops⟩
  · exact .inr ((drive_invoke_diverges_iff ok hs lookup code sig).mpr (.inr forever))

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
