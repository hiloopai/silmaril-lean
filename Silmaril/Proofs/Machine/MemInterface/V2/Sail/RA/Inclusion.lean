module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Control
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Simulation

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso Simulation

variable {T Q : Type} {P : Control.Program x86Interface T Q}
    {q q' : Q} {es : List (XEvent T)} {m u : Mem}

theorem ordinary (h : Visible.Runs P.schedule q es q') (t : T) (a : Nat) (xs ys : List Byte) :
    .rmw t a xs ys ∉ es := by
  obtain ⟨zs, path, rfl⟩ := h
  induction path with
  | refl => simp [Visible.events]
  | @stepL _ z _ _ _ step _ ih =>
    cases z with
    | silent => exact ih
    | env => exact ih
    | effect =>
      obtain ⟨_, _, _, obs⟩ := step
      cases obs <;> simp [Visible.events, ih]

variable [DecidableEq T] {v : XState T}

/-- Both control endpoints, the entire visible instruction word and
the drained partial byte memory are preserved. -/
theorem of_tso (h : Visible.Runs (P.run Control.tso XFlush) (q, xembed m) es (q', v))
    (empty : ∀ t, v.buffer t = []) : Runs P q q' m es v.memory := by
  obtain ⟨hc, hm⟩ := (Visible.tso_execution_iff P _ _ _ _ _ (.inr (fun _ => rfl))).mp h
  exact (runs_iff ..).mpr ⟨hc, tso_execution hm empty (ordinary hc)⟩

/-- Composition with the existing Sail SC-to-TSO embedding. -/
theorem of_sc (h : Visible.Runs (P.run Control.sc Control.noEnv) (q, m) es (q', u)) :
    Runs P q q' m es u :=
  of_tso (Visible.of_sc h) (fun _ => rfl)

-- Only finitely many threads can have pending writes after finitely
-- many instructions from empty buffers. The thread type may be infinite.
private def Supported (s : XState T) (ts : List T) : Prop :=
  ∀ j, j ∉ ts → s.buffer j = []

private theorem supported_flushes {s : XState T} {ts : List T}
    (h : XFlushes s v) (hs : Supported s ts) : Supported v ts := by
  induction h with
  | refl => exact hs
  | tail _ step ih =>
    cases step with
    | head t a bs rest oldest =>
      intro j hj
      have ne : j ≠ t := by
        rintro rfl
        rw [ih j hj] at oldest
        cases oldest
      simpa [ne] using ih j hj

private theorem supported_run {s : XState T} (h : Execution XWeakStep s es v)
    (hs : ∃ ts, Supported s ts) : ∃ ts, Supported v ts := by
  induction h with
  | nil => exact hs
  | cons step _ ih =>
    obtain ⟨ts, hs⟩ := hs
    obtain ⟨x, y, pre, instr, post⟩ := step
    have hx := supported_flushes pre hs
    apply ih
    cases instr with
    | store t a bs =>
      refine ⟨t :: ts, supported_flushes post ?_⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      simpa [enqueue, hj.1] using hx j hj.2
    | load | fence | rmw => exact ⟨ts, supported_flushes post hx⟩

private theorem drain_one (t : T) (ws : List (Nat × List Byte)) (s : XState T)
    (eq : s.buffer t = ws) :
    ∃ v, XFlushes s v ∧ v.buffer = Function.update s.buffer t [] := by
  induction ws generalizing s with
  | nil => exact ⟨s, .refl, by simp [← eq]⟩
  | cons w ws ih =>
    rcases w with ⟨a, bs⟩
    have step := XFlush.head s t a bs ws eq
    obtain ⟨v, hv, buf⟩ := ih ⟨writeMem s.memory a bs, Function.update s.buffer t ws⟩ (by simp)
    exact ⟨v, hv.head step, by simpa using buf⟩

private theorem drain_all {ts : List T} (h : Supported v ts) :
    ∃ w, XFlushes v w ∧ ∀ t, w.buffer t = [] := by
  induction ts generalizing v with
  | nil => exact ⟨v, .refl, fun t => h t (by simp)⟩
  | cons t ts ih =>
    obtain ⟨z, steps, buf⟩ := drain_one t _ v rfl
    have hz : Supported z ts := by
      intro j hj
      rw [buf]
      by_cases ht : j = t
      · simp [ht]
      · simpa [ht] using h j (by simp [ht, hj])
    obtain ⟨w, tail, empty⟩ := ih hz
    exact ⟨w, steps.trans tail, empty⟩

/-- For any finite prefix the word and residual control are preserved.
The endpoint memory agrees after some finite additional propagation. -/
theorem of_tso_prefix (h : Visible.Runs (P.run Control.tso XFlush) (q, xembed m) es (q', v)) :
    ∃ w, XFlushes v w ∧ (∀ t, w.buffer t = []) ∧ Runs P q q' m es w.memory := by
  obtain ⟨hc, hm⟩ := (Visible.tso_execution_iff P _ _ _ _ _ (.inr (fun _ => rfl))).mp h
  obtain ⟨ts, hs⟩ := supported_run hm ⟨[], fun _ _ => rfl⟩
  obtain ⟨w, steps, empty⟩ := drain_all hs
  exact ⟨w, steps, empty, of_tso ((Visible.tso_iff ..).mpr ⟨hc, v, hm, steps⟩) empty⟩

theorem finite_flush {s : XState T} (h : XFlush s v) (hs : FiniteBuffers s) : FiniteBuffers v := by
  obtain ⟨ts, ht⟩ := hs
  exact ⟨ts, supported_flushes (.single h) ht⟩

theorem finite_step {s : XState T} {e : XEvent T} (h : XWeakStep s e v)
    (hs : FiniteBuffers s) : FiniteBuffers v :=
  supported_run (.cons h (.nil _)) hs

theorem fit_exists (h : FiniteBuffers v) (k : Nat) : ∃ b, Fits k b v := by
  obtain ⟨_, hs⟩ := h
  obtain ⟨_, steps, empty⟩ := drain_all hs
  obtain ⟨l, back⟩ := Simulation.Proofs.flushes steps k
  obtain ⟨b, fit, _⟩ := back _ (Simulation.Proofs.empty_fit empty l)
  exact ⟨b, fit⟩

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
