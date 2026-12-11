module

public import Silmaril.Machine.Ghidra.Backends.Bounds.Defs

namespace Silmaril.Machine.Ghidra.Backends.Proofs

open Varint

/-- Every temporary cell is representable, including entries shadowed by later writes. -/
@[expose] public def safe (s : Scratch) : Prop :=
  fits s.regs ∧ ∀ cell ∈ s.temps, cell.2.1 ∈ [1, 4, 8] ∧ cell.2.2 < modulus cell.2.1

public theorem initial (x : UInt64) : fits { rdi := x.toNat } :=
  ⟨x.toNat_lt, by simp [modulus]⟩

public theorem start (r : Regs) (hr : fits r) : safe ⟨r, []⟩ := by
  simp [safe, hr]

public theorem read_safe {s : Scratch} {a : Varnode} {v : Nat}
    (hs : safe s) (h : s.read a = .ok v) :
    a.size ∈ [1, 4, 8] ∧ v < modulus a.size := by
  obtain ⟨⟨di, ax, cf, of_, sf, pf, zf⟩, temps⟩ := hs
  cases a <;> simp only [Scratch.read, Except.ok.injEq, reduceCtorEq] at h
  case k n x =>
    split at h
    · rename_i valid
      cases h
      simpa [Varnode.size] using valid
    · contradiction
  case u i n =>
    split at h
    · rename_i addr size x found
      have valid := temps _ (List.mem_of_find?_eq_some found)
      split at h
      · rename_i width
        cases h
        cases eq_of_beq width
        exact valid
      · contradiction
    · contradiction
  case EAX =>
    subst v
    exact ⟨by decide, Nat.mod_lt _ (by decide)⟩
  all_goals subst v; exact ⟨by decide, by assumption⟩

public theorem write_safe {s t : Scratch} {d : Varnode} {v : Nat}
    (hs : safe s) (hv : v < modulus d.size) (h : s.write d v = .ok t) : safe t := by
  obtain ⟨⟨di, ax, cf, of_, sf, pf, zf⟩, temps⟩ := hs
  cases d <;> simp only [Scratch.write, Except.ok.injEq, reduceCtorEq] at h
  case u i n =>
    split at h
    · rename_i valid
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
      refine ⟨⟨di, ax, cf, of_, sf, pf, zf⟩, ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨⟨valid.2, hv⟩, temps⟩
    · contradiction
  case EAX =>
    subst t
    refine ⟨⟨di, ?_, cf, of_, sf, pf, zf⟩, temps⟩
    -- The retained high half and the new low half together fit in RAX.
    simp only [Varnode.size, modulus, Nat.reduceMul, Nat.reducePow] at ax hv ⊢
    omega
  all_goals
    subst t
    refine ⟨?_, temps⟩
    simp only [Varnode.size] at hv
    simp [fits, *]

end Silmaril.Machine.Ghidra.Backends.Proofs
