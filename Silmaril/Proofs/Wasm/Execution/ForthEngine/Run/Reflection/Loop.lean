module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Exits

/-! # Unrolling real loop executions, with a strict bound on the remaining Core path -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {f : Frame} {body : Expr} {c : Config H} {N n : Nat} {out : List Admin}

abbrev loop (body : Expr) := [Instr.loop (.value i32) body]

private theorem unroll (exit : LabelExit n [] c.code out)
    (path : StepsN P host N ⟨s, f, expression (loop body)⟩ c) :
    ∃ (d : Config H) (next : List Admin) (M : Nat), M < N ∧
      Steps P host ⟨s, f, expression body⟩ d ∧ LabelExit 0 (loop body) d.code next ∧
      StepsN P host M ⟨d.store, d.frame, next⟩ c := by
  cases path with
  | refl =>
    exact (labelExit_stuck (P := P) (host := host) (s := s) (f := f) exit _
      (Step.loop (vs := []) (t₁ := []) (t₂ := [Validation.Ty.i32]) rfl rfl)).elim
  | head h rest =>
    obtain ⟨_, _, rfl⟩ := h.loop_inv
    obtain ⟨d, m, run, _, ⟨rfl, _⟩ | ⟨next, _, hx, hr⟩⟩ :=
      stepsN_label_split rest (labelExit_stuck exit)
    · exact (noLabelExit exit).elim
    · exact ⟨d, next, _, by omega, stepsN_steps run, hx, hr⟩

variable {B : Type} (frame : B → Frame) (budget : B → Option Nat)
  (call : Store H → Store H → Result → Prop) (ready : Store H → Prop)

/-- One iteration either finishes or goes back to the same loop with
the frame encoding the remaining budget. -/
def IterationExit (frame : B → Frame) (budget : B → Option Nat)
    (call : Store H → Store H → Result → Prop) (ready : Store H → Prop)
    (body : Expr) (b : B) (s : Store H) (d : Config H) (next : List Admin) : Prop :=
  (∃ k r, Executes call (budget b) k s d.store r ∧ next = r.toAdmin) ∨
    ∃ b', budget b = (budget b').map Nat.succ ∧ call s d.store (status 0) ∧
      ready d.store ∧ d.frame = frame b' ∧ next = expression (loop body)

def Unrolls (P : Profile) (host : HostSemantics H) (frame : B → Frame) (budget : B → Option Nat)
    (call : Store H → Store H → Result → Prop) (ready : Store H → Prop) (body : Expr) : Prop :=
  ∀ {b s d next}, ready s → Steps P host ⟨s, frame b, expression body⟩ d →
    LabelExit 0 (loop body) d.code next → IterationExit frame budget call ready body b s d next

variable {frame budget call ready} {b : B}

theorem loopFinite (trip : Unrolls P host frame budget call ready body) (hs : ready s)
    (run : Steps P host ⟨s, frame b, expression (loop body)⟩ c) (exit : LabelExit n [] c.code out) :
    ∃ k r, Executes call (budget b) k s c.store r ∧ c.code = r.toAdmin := by
  obtain ⟨N, path⟩ := stepsN_of_steps run
  clear run
  induction N using Nat.strongRecOn generalizing b s with
  | ind N ih =>
    obtain ⟨d, next, M, lt, start, hx, tail⟩ := unroll exit path
    rcases trip hs start hx with ⟨k, r, done, rfl⟩ | ⟨b', eq, hc, hd, hf, rfl⟩
    · rw [← fromStuck (fun _ => Step.result_stuck r) (stepsN_steps tail)]
      exact ⟨k, r, done, rfl⟩
    · rw [hf] at tail
      obtain ⟨k, r, done, hr⟩ := ih M lt hd tail
      rw [eq]
      exact ⟨_, r, .more hc done, hr⟩

theorem loopInfinite (trip : Unrolls P host frame budget call ready body) (hs : ready s)
    (run : Diverges P host ⟨s, frame b, expression (loop body)⟩) :
    Diverges P host ⟨s, frame b, expression body⟩ ∨
      ∃ t b', budget b = (budget b').map Nat.succ ∧ call s t (status 0) ∧ ready t ∧
        Diverges P host ⟨t, frame b', expression (loop body)⟩ := by
  obtain ⟨_, head, run⟩ := run.unfold
  obtain ⟨_, _, rfl⟩ := head.loop_inv
  rcases diverges_label_split run with inside | ⟨d, next, start, hx, tail⟩
  · exact .inl inside
  rcases trip hs start hx with ⟨_, r, _, rfl⟩ | ⟨b', eq, hc, hd, hf, rfl⟩
  · obtain ⟨_, step, _⟩ := tail.unfold
    exact (Step.result_stuck r step).elim
  · exact .inr ⟨d.store, b', eq, hc, hd, hf ▸ tail⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
