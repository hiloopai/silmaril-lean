module

public import Silmaril.X86.CPUID.Specs.Visibility.Defs

public section
namespace Silmaril.Proofs.X86.CPUID.Specs

open Silmaril.X86.CPUID Silmaril.X86.CPUID.Specs GoldmontMaxval

variable {p : QueryPolicy} {u c : Oracle} {s : MSRState} {q : CPUIDQuery}

private theorem basic_support (hb : classify q.leaf = .basic) :
    p.supports c q ↔ classify (p.reported c).basic = .basic ∧
      q.leaf ≤ (p.reported c).basic ∧ (p.subleaves q.leaf).admits q.subleaf := by
  simp [QueryPolicy.supports, QueryPolicy.admits, QueryPolicy.inRange, hb, and_assoc]

theorem maxval_support (h : Matches p u s c) (hb : classify q.leaf = .basic) :
    p.supports c q ↔ p.supports u q ∧ gate s q.leaf := by
  have h0 : p.supports u ⟨0, 0⟩ := by
    have hp := h.baseline
    simp only [profile, Bool.and_eq_true] at hp
    exact hp.1.1.1.1
  have hu := ((basic_support (q := ⟨0, 0⟩) rfl).mp h0).1
  rw [basic_support hb, basic_support hb, h.maximum]
  by_cases hl : limited s = true
  · have h2 : classify 2 = .basic := rfl
    simp [gate, hl, hb, hu, h2]
    exact ⟨fun ⟨hle, hi⟩ => ⟨⟨Nat.le_trans hle (Nat.le_of_lt h.above), hi⟩, hle⟩,
      fun ⟨ha, hle⟩ => ⟨hle, ha.2⟩⟩
  · simp [gate, hl]

end Silmaril.Proofs.X86.CPUID.Specs
