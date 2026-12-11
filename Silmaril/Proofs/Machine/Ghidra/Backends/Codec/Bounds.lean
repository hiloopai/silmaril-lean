module

public import Silmaril.Machine.Ghidra.Backends.Codec.Bounds.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Defs

namespace Silmaril.Machine.Ghidra.Backends.Codec.Proofs

open Varint.Codec

/-- Every temporary cell is representable, including entries shadowed by later writes. -/
@[expose] public def safe (s : Scratch) : Prop :=
  fits s.regs ∧ ∀ cell ∈ s.temps, cell.2.1 ∈ [1, 4, 8] ∧ cell.2.2 < modulus cell.2.1

public theorem initial_fits (entry : Entry) (l : Layout) (x : UInt64)
    (valid : l.valid = true) : fits (initial entry l x) := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have := x.toNat_lt
  simp [fits, initial, modulus]
  split <;> omega

public theorem load_fits {l : Layout} {s t : State} {addr v : Nat}
    (h : load l s addr = .ok (v, t)) : v < modulus 1 := by
  simp only [load, bind, Except.bind] at h
  split at h
  · contradiction
  split at h
  · rename_i byte found
    cases h
    exact byte.toNat_lt
  · contradiction

public theorem start (r : Regs) (hr : fits r) : safe ⟨r, []⟩ := by
  simp [safe, hr]

public theorem read_safe {s : Scratch} {a : Varnode} {v : Nat}
    (hs : safe s) (h : s.read a = .ok v) :
    a.size ∈ [1, 4, 8] ∧ v < modulus a.size := by
  obtain ⟨⟨di, si, sp, ax, cx, dx, r8, r9, cf, of_, sf, zf, pf⟩, temps⟩ := hs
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
  all_goals
    subst v
    refine ⟨by decide, ?_⟩
    first | assumption | exact Nat.mod_lt _ (by decide)

private theorem replaceLow32_fits {old v : Nat} (ho : old < modulus 8) (hv : v < modulus 4) :
    replaceLow32 old v < modulus 8 := by
  simp only [replaceLow32, modulus, Nat.reduceMul, Nat.reducePow] at ho hv ⊢
  omega

public theorem write_safe {s t : Scratch} {d : Varnode} {v : Nat}
    (hs : safe s) (hv : v < modulus d.size) (h : s.write d v = .ok t) : safe t := by
  obtain ⟨regs, temps⟩ := hs
  cases d <;> simp only [Scratch.write, Except.ok.injEq, reduceCtorEq] at h
  case u i n =>
    split at h
    · rename_i valid
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
      refine ⟨regs, ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨⟨valid.2, hv⟩, temps⟩
    · contradiction
  all_goals
    subst t
    refine ⟨?_, temps⟩
    simp only [Varnode.size] at hv
    unfold fits at regs
    simp [fits, regs, hv, replaceLow32_fits]

end Silmaril.Machine.Ghidra.Backends.Codec.Proofs
