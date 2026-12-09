module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Rank
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Cleanup
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

/-- Every actual native step either strictly descends or is a SAME-configuration eligible host-D step. -/
theorem descent {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : Lookup R hk schedule) {c : Control k} (hadm : Admitted R hk schedule c)
    {d : V1.Execution.Config (Fin k)} (hs : Step host (config hk schedule c) d) :
    Lt (rank schedule d) (rank schedule (config hk schedule c)) ∨
      (Eligible host R hk schedule (config hk schedule c) ∧ d = config hk schedule c) := by
  cases c with
  | entry =>
    left
    rw [entry_successor hs]
    simp only [config, rank_entry, rank_body, Lt]
    left; omega
  | body remaining p s =>
    left
    cases remaining with
    | nil =>
      rw [body_nil_successor hs]
      simp only [config, rank_frame, rank_body, List.length_nil, Lt]
      left; omega
    | cons i remaining =>
      rw [body_call_successor hs]
      simp only [config, rank_parked, rank_body, List.length_cons, Lt]
      left; omega
  | parked i remaining p s =>
    rcases (parked_step_iff host hk i remaining p s (hl _ _ _ _ hadm) d).mp hs with
      ⟨t, q, hr, rfl⟩ | ⟨t, hr, rfl⟩ | ⟨hd, rfl⟩
    · left
      simp only [config, rank_body, rank_parked, Lt]
      left; omega
    · left
      simp only [config, rank_trapped, rank_parked, Lt]
      left; omega
    · exact .inr ⟨⟨i, remaining, p, s, hadm, rfl, hd⟩, rfl⟩
  | trapped p tail s =>
    left
    rcases trapped_strict_successor hs with ⟨q, rest, rfl, hn⟩ | he
    · simp only [config, rank_trapped, Lt]
      right
      exact ⟨trivial, by omega⟩
    · rw [he]
      simp only [config, rank_frame, rank_trapped, Lt]
      left; omega
  | frame s r =>
    left
    rw [(frame_successor hs).2]
    simp only [config, rank_done, rank_frame, Lt]
    left; omega
  | done s r => exact (result_no_step hs).elim

theorem reachable_descent {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c d : V1.Execution.Config (Fin k)} (hc : Steps host (NoStart.initial (prepared hk schedule)) c)
    (hs : Step host c d) : Lt (rank schedule d) (rank schedule c) ∨ (Eligible host R hk schedule c ∧ d = c) := by
  obtain ⟨q, rfl, hadm⟩ := reachable ha hl hc
  exact descent hl hadm hs

theorem trace_prefix {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) (n : Nat) : Steps host (NoStart.initial (prepared hk schedule)) (g n) := by
  induction n with
  | zero => rw [h0]
  | succ n ih => exact ih.tail (hs n)
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
