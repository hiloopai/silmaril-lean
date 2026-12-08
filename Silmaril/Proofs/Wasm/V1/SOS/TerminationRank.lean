module

public import Silmaril.Proofs.Wasm.V1.SOS.Termination
public import Silmaril.Proofs.Wasm.V1.SOS.TerminationExit

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det

 theorem lift_label {H : Type} {s : Store H} {f : Frame} {a : Admin} {tail out : List Admin}
    (ha : Quiet a)
    (hi : ∀ d, Step .spec Reflection.targetHost ⟨s, f, a :: tail⟩ d → d = ⟨s, f, out⟩)
    {d : Config H} (h : Step .spec Reflection.targetHost ⟨s, f, [.label 0 [] (a :: tail)]⟩ d) :
    d = ⟨s, f, [.label 0 [] out]⟩ := by
  rcases h.label_inv with ⟨s', f', is', hs, hd⟩ | ⟨out, hx, _⟩
  · have he := hi _ hs
    cases he
    exact hd
  · exact False.elim (quiet_label_exit ha hx)

 theorem lift_frame {H : Type} {s : Store H} {f : Frame} {a : Admin} {tail out : List Admin}
    (ha : Quiet a)
    (hi : ∀ d, Step .spec Reflection.targetHost ⟨s, f, a :: tail⟩ d → d = ⟨s, f, out⟩)
    {d : Config H} (h : Step .spec Reflection.targetHost ⟨s, f, [.frame 0 f (a :: tail)]⟩ d) :
    d = ⟨s, f, [.frame 0 f out]⟩ := by
  rcases h.frame_inv with ⟨s', f', is', hs, hd⟩ | ⟨out, hx, _⟩
  · have he := hi _ hs
    cases he
    exact hd
  · exact False.elim (quiet_frame_exit ha hx)

 theorem frame_label_inv {H : Type} {s : Store H} {f : Frame} {body : List Admin} {d : Config H}
    (h : Step .spec Reflection.targetHost ⟨s, f, [.frame 0 f [.label 0 [] body]]⟩ d) :
    ∃ s' f' code, Step .spec Reflection.targetHost ⟨s, f, [.label 0 [] body]⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', f, [.frame 0 f' code]⟩ := by
  rcases h.frame_inv with hi | ⟨out, hx, _⟩
  · exact hi
  · exact False.elim (quiet_frame_exit (a := .label 0 [] body) trivial hx)

 theorem framed_nop {H : Type} {s : Store H} {f : Frame} {tail : List Admin} {d : Config H}
    (h : Step .spec Reflection.targetHost
      ⟨s, f, [.frame 0 f [.label 0 [] (.plain .nop :: tail)]]⟩ d) :
    d = ⟨s, f, [.frame 0 f [.label 0 [] tail]]⟩ :=
  lift_frame (a := .label 0 [] _) trivial
    (fun _ h => lift_label (a := .plain .nop) trivial (fun _ h => nop_prefix h) h) h

 theorem body_zero {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n (.body 0)) d) : d = config H n .labelTrap := by
  exact lift_frame (a := .label 0 [] _) trivial
    (fun _ h => lift_label (a := .plain .unreachable) trivial (fun _ h => unreachable_step h) h) h

 theorem body_succ {H : Type} {n k : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n (.body (k+1))) d) : d = config H n (.body k) := by
  exact lift_frame (a := .label 0 [] _) trivial
    (fun _ h => lift_label (a := .plain .nop) trivial (fun _ h => nop_prefix h) h) h

 theorem label_trap {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .labelTrap) d) : d = config H n .frameTrap := by
  apply lift_frame (a := .label 0 [] _) trivial (fun _ h => ?_) h
  rcases h.label_inv with ⟨s', f', is', hs, _⟩ | ⟨out, hx, hd⟩
  · exact False.elim (not_step_trap hs)
  · rw [trap_label_exit hx] at hd
    exact hd

 theorem frame_trap {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .frameTrap) d) : d = config H n .done := by
  rcases h.frame_inv with ⟨s', f', is', hs, _⟩ | ⟨out, hx, hd⟩
  · exact False.elim (not_step_trap hs)
  · rw [trap_frame_exit hx] at hd
    exact hd

 theorem descent {H : Type} {n : Nat} {p : Phase} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n p) d) :
    ∃ q, d = config H n q ∧ rank n q < rank n p := by
  cases p with
  | invoke => exact ⟨.body n, invoke_successor h, by simp [rank]⟩
  | body k =>
    cases k with
    | zero => exact ⟨.labelTrap, body_zero h, by simp [rank]⟩
    | succ k => exact ⟨.body k, body_succ h, by simp [rank]⟩
  | labelTrap => exact ⟨.frameTrap, label_trap h, by simp [rank]⟩
  | frameTrap => exact ⟨.done, frame_trap h, by simp [rank]⟩
  | done => exact False.elim (not_step_trap h)

 theorem reachable {H : Type} {n : Nat} {c : Config H}
    (h : Steps .spec Reflection.targetHost (Reflection.entry H n) c) :
    ∃ p, c = config H n p ∧ rank n p ≤ n + 4 := by
  induction h with
  | refl => exact ⟨.invoke, rfl, Nat.le_refl _⟩
  | tail _ ht ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨q, hq, hr⟩ := descent ht
    exact ⟨q, hq, Nat.le_trans (Nat.le_of_lt hr) hp⟩

 theorem no_divergence (H : Type) (n : Nat) (p : Phase) :
    ¬ Diverges .spec Reflection.targetHost (config H n p) := by
  have aux : ∀ k p, rank n p = k → ¬ Diverges .spec Reflection.targetHost (config H n p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, hq, hr⟩ := descent hs
      rw [hq] at hd
      exact ih (rank n q) (by omega) q rfl hd
  exact aux (rank n p) p rfl

 theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (Reflection.entry H n) ↔ b = .traps := by
  change ((∃ (d : Config H) (r : Result), Steps .spec Reflection.targetHost (Reflection.entry H n) d ∧
    d.code = r.toAdmin ∧ b = r.toBehaviour) ∨
    b = .diverges ∧ Diverges .spec Reflection.targetHost (Reflection.entry H n)) ↔ _
  constructor
  · rintro (⟨d, r, hs, hc, hb⟩ | ⟨_, hd⟩)
    · exact (Reflection.finite_observation_iff H n b).mp ⟨d, r, ⟨hs, hc⟩, hb⟩
    · exact False.elim (no_divergence H n .invoke hd)
  · intro hb
    obtain ⟨d, r, ⟨hs, hc⟩, he⟩ := (Reflection.finite_observation_iff H n b).mpr hb
    exact .inl ⟨d, r, hs, hc, he⟩

 theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (Reflection.entry H n) = {Behaviour.traps} := by
  ext b
  exact behaviour_iff H n b
end Silmaril.Wasm.V1.SOS.Termination.Proofs
