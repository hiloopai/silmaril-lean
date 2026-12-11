module

public import Silmaril.X86.CPUID.Specs.CpuInfo.Defs

public section
namespace Silmaril.Proofs.X86.CPUID.Specs

open Silmaril.X86.CPUID Silmaril.X86.CPUID.Specs
open Decode

theorem cpuInfo_supported {fuel p platform c x} (h : cpuInfo? fuel p platform c = some x) :
    p.supports c ⟨0, 0⟩ ∧ p.supports c ⟨0x80000002, 0⟩ ∧ p.supports c ⟨0x80000003, 0⟩ ∧
      p.supports c ⟨0x80000004, 0⟩ ∧ p.supports c ⟨0xb, 0⟩ ∧ p.supports c ⟨0xb, 1⟩ := by
  simp only [cpuInfo?, vendor?, brand?, topology?, QueryPolicy.read?, bind, Option.bind_eq_some_iff] at h
  grind

theorem scan_entry {p c i fuel xs k n}
    (h : scanCaches p c i fuel = some xs) (hm : (k, n) ∈ xs) :
    ∃ j, i ≤ j ∧ j < i + fuel ∧ j < 2^32 ∧
      ∃ w, p.read? c ⟨4, UInt32.ofNat j⟩ = some w ∧ slot? w = some k ∧ cacheKiB? w = some n := by
  induction fuel generalizing i xs with
  | zero => simp [scanCaches] at h
  | succ fuel ih =>
    simp only [scanCaches, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hi, w, hw, tail⟩ := h
    split at tail
    · simp_all
    · simp only [Option.bind_eq_some_iff] at tail
      obtain ⟨k', hk, n', hn, rest, hr, _, _, he⟩ := tail
      simp only [pure, Option.some.injEq] at he
      subst xs
      cases List.mem_cons.mp hm with
      | inl he =>
        cases he
        exact ⟨i, le_rfl, by omega, by simpa [guard] using hi, w, hw, hk, hn⟩
      | inr ht =>
        obtain ⟨j, hj, hb, hg, rest⟩ := ih hr ht
        exact ⟨j, by omega, by omega, hg, rest⟩

end Silmaril.Proofs.X86.CPUID.Specs
