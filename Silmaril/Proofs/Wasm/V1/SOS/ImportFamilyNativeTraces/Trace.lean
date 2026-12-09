module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Descent
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

/-- The minimum is ATTAINED along the given sequence, not in an alternate execution. -/
theorem attained_min (f : Nat → Nat × Nat) : ∃ n, ∀ m, ¬ Lt (f m) (f n) := by
  classical
  have hp : ∃ p : Nat, ∃ n, (f n).1 = p := ⟨(f 0).1, 0, rfl⟩
  let p := Nat.find hp
  obtain ⟨np, hnp⟩ := Nat.find_spec hp
  have hq : ∃ q : Nat, ∃ n, (f n).1 = p ∧ (f n).2 = q := ⟨(f np).2, np, hnp, rfl⟩
  let q := Nat.find hq
  obtain ⟨n, hpn, hqn⟩ := Nat.find_spec hq
  refine ⟨n, ?_⟩
  intro m hlt
  rcases hlt with hlt | ⟨he, hlt⟩
  · have hge : p ≤ (f m).1 := Nat.find_min' hp ⟨m, rfl⟩
    omega
  · have hpm : (f m).1 = p := he.trans hpn
    have hge : q ≤ (f m).2 := Nat.find_min' hq ⟨m, hpm, rfl⟩
    omega

/-- A constant suffix of THIS original trace, at an attained minimum native rank.
This need not start at the first selected D self-step. -/
theorem constant_suffix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n, Eligible host R hk schedule (g n) ∧ ∀ m, g (n + m) = g n := by
  obtain ⟨n, hmin⟩ := attained_min (fun m => rank schedule (g m))
  have hd (m : Nat) := reachable_descent ha hl (trace_prefix g h0 hs m) (hs m)
  have he : Eligible host R hk schedule (g n) ∧ g (n + 1) = g n := by
    rcases hd n with hlt | he
    · exact (hmin (n + 1) hlt).elim
    · exact he
  refine ⟨n, he.1, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rcases hd (n + m) with hlt | ⟨_, heq⟩
    · rw [ih] at hlt
      exact (hmin (n + m + 1) hlt).elim
    · calc
        g (n + (m + 1)) = g (n + m + 1) := congrArg g (by omega)
        _ = g (n + m) := heq
        _ = g n := ih

/-- Exact original pending token/store/prefix, with an actual constant suffix of the SAME trace. -/
theorem original_constant_suffix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n i remaining p s, History R hk schedule (i :: remaining) p s ∧
      g n = parked hk i remaining p s ∧ host i s [] .diverged ∧
      Steps host (NoStart.initial (prepared hk schedule)) (g n) ∧ ∀ m, g (n + m) = g n := by
  obtain ⟨n, ⟨i, remaining, p, s, hh, hc, hD⟩, hconst⟩ := constant_suffix ha hl g h0 hs
  exact ⟨n, i, remaining, p, s, hh, hc, hD, trace_prefix g h0 hs n, hconst⟩

/-- The FIRST selected D self-step in the ORIGINAL trace; all earlier actual steps strictly descend.
No assertion that this first self-step begins the eventual constant suffix. -/
theorem original_first_self_step {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n i remaining p s, History R hk schedule (i :: remaining) p s ∧
      g n = parked hk i remaining p s ∧ host i s [] .diverged ∧ g (n + 1) = g n ∧
      Steps host (NoStart.initial (prepared hk schedule)) (g n) ∧
      ∀ m < n, Lt (rank schedule (g (m + 1))) (rank schedule (g m)) := by
  classical
  have hex : ∃ n, Eligible host R hk schedule (g n) ∧ g (n + 1) = g n := by
    obtain ⟨n, he, hc⟩ := constant_suffix ha hl g h0 hs
    exact ⟨n, he, hc 1⟩
  let n := Nat.find hex
  obtain ⟨⟨i, remaining, p, s, hh, he, hD⟩, hself⟩ := Nat.find_spec hex
  refine ⟨n, i, remaining, p, s, hh, he, hD, hself, trace_prefix g h0 hs n, ?_⟩
  intro m hm
  rcases reachable_descent ha hl (trace_prefix g h0 hs m) (hs m) with hlt | he
  · exact hlt
  · exact (Nat.find_min hex hm he).elim
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
