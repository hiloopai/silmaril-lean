module

public import Silmaril.Process.LPS.LoaderMm.Memory
public import Silmaril.Process.LPS.Machines.ProcessMemorySupport

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Process.LPS.LoaderMm

open Silmaril.Process
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

private theorem subtract_any (r : Region) (a n addr : Nat) (access : Access) :
    (Machines.Region.subtract r a (a + n)).any
        (fun s => decide (s.Contains addr) && s.permissions.allows access) =
      (decide (outsideRange a n addr) &&
        (decide (r.Contains addr) && r.permissions.allows access)) := by
  apply Bool.eq_iff_iff.mpr
  unfold Machines.Region.subtract
  split <;> split <;>
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.false_eq_true, false_or, or_false]
  all_goals
    by_cases h : r.permissions.allows access = true
    · simp only [h, and_true]
      simp only [Silmaril.Process.Region.Contains, outsideRange]
      first | omega | exact ⟨False.elim, fun ⟨hSide, hLo, hHi⟩ => by rcases hSide with hLeft | hRight <;> omega⟩
    · simp [h]

theorem subtract_regions_permissions (rs : List Region) (a n addr : Nat) (access : Access) :
    (regionsSubtract rs a (a + n)).any
        (fun s => decide (s.Contains addr) && s.permissions.allows access) =
      (decide (outsideRange a n addr) &&
        rs.any (fun s => decide (s.Contains addr) && s.permissions.allows access)) := by
  induction rs with
  | nil => simp [regionsSubtract]
  | cons r rs ih =>
    simp only [regionsSubtract, List.flatMap_cons, List.any_append, List.any_cons] at ih ⊢
    rw [subtract_any, ih, Bool.and_or_distrib_left]

theorem protectRange_permits (mem : Memory) (a n addr : Nat) (p : Permissions) (access : Access) :
    (protectRange mem a n p).permits access addr =
      if a ≤ addr ∧ addr < a + n then p.allows access else mem.permits access addr := by
  by_cases empty : n = 0
  · simp [protectRange, empty]
  simp only [protectRange, empty, ite_false, Memory.permits, List.any_cons,
    subtract_regions_permissions]
  change (decide (a ≤ addr ∧ addr < a + n) && p.allows access ||
    decide (outsideRange a n addr) && _) = _
  by_cases inside : a ≤ addr ∧ addr < a + n
  · have h : ¬ outsideRange a n addr := by unfold outsideRange; omega
    simp [inside, h]
  · have h : outsideRange a n addr := by unfold outsideRange; omega
    simp [inside, h]

theorem protectRange_bytes (mem : Memory) (a n : Nat) (p : Permissions) :
    (protectRange mem a n p).bytes = mem.bytes := by
  unfold protectRange
  split <;> rfl

private theorem fold_frame {α : Type} (step : Memory → α → Memory) (addr : Nat)
    (args : List α) (mem : Memory)
    (h : ∀ x ∈ args, ∀ m, SameMemoryAt m (step m x) addr) :
    SameMemoryAt mem (args.foldl step mem) addr := by
  induction args generalizing mem with
  | nil => exact .refl _ _
  | cons x xs ih =>
    exact (h x (by simp) mem).trans
      (ih (step mem x) fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem fold_bytes_frame {α : Type} (step : ByteMemory → α → ByteMemory) (addr : Nat)
    (args : List α) (mem : ByteMemory)
    (h : ∀ x ∈ args, ∀ m, (step m x).get? addr = m.get? addr) :
    (args.foldl step mem).get? addr = mem.get? addr := by
  induction args generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (step mem x) fun y hy => h y (List.mem_cons_of_mem _ hy)).trans (h x (by simp) mem)

theorem applyMemoryEffect_frame (mem : Memory) (eff : SyscallEffect) (addr : Nat)
    (frame : MemoryEffectFrame eff addr) : SameMemoryAt mem (applyMemoryEffect mem eff) addr := by
  let unmapped := eff.unmaps.foldl (fun acc u => unmapRange acc u.1.toNat u.2.toNat) mem
  let zeroed := eff.zeros.foldl (fun acc z => zeroRange acc z.1.toNat z.2.toNat) unmapped
  let copied := eff.copies.foldl (copyRange mem) zeroed
  let written := eff.writes.foldl
    (fun acc w => { acc with bytes := installWrapping acc.bytes w.1.toNat w.2 }) copied
  have unmaps := fold_frame (fun acc (u : Word × Word) => unmapRange acc u.1.toNat u.2.toNat)
    addr eff.unmaps mem fun (a, n) hu m => by
      refine ⟨?_, fun access => ?_⟩
      · apply fold_bytes_frame
        intro k hk b
        have ne : (a.toNat + k) % 2 ^ 64 ≠ addr :=
          frame.unmapBytes (a, n) hu k (List.mem_range.mp hk)
        change (b.erase ((a.toNat + k) % 2 ^ 64))[addr]? = b[addr]?
        rw [Std.ExtHashMap.getElem?_erase]
        simp only [beq_iff_eq, ne, ite_false]
      · have ho : outsideRange a.toNat n.toNat addr := frame.unmapRegions (a, n) hu
        simp [unmapRange, Memory.permits, subtract_regions_permissions, ho]
  have zeros := fold_frame (fun acc (z : Word × Word) => zeroRange acc z.1.toNat z.2.toNat)
    addr eff.zeros unmapped fun (a, n) hz m => by
      refine ⟨?_, fun access => ?_⟩
      · apply installWrapping_outside_mod
        simpa only [List.length_replicate] using frame.zeroBytes (a, n) hz
      · have ho : outsideRange a.toNat n.toNat addr := frame.zeroRegions (a, n) hz
        have hi : ¬ (a.toNat ≤ addr ∧ addr < a.toNat + n.toNat) := by
          unfold outsideRange at ho
          omega
        simp only [zeroRange, Memory.permits, List.any_cons, subtract_regions_permissions]
        change (decide (a.toNat ≤ addr ∧ addr < a.toNat + n.toNat) && _ ||
          decide (outsideRange a.toNat n.toNat addr) && _) = _
        simp [hi, ho]
  have copies := fold_frame (copyRange mem) addr eff.copies zeroed fun c hc m => by
    refine ⟨fold_bytes_frame _ _ _ _ ?_, fun _ => rfl⟩
    intro k hk b
    have ne : (c.dst.toNat + k) % 2 ^ 64 ≠ addr := frame.copies c hc k (List.mem_range.mp hk)
    dsimp only
    split
    · change (b.insert ((c.dst.toNat + k) % 2 ^ 64) _)[addr]? = b[addr]?
      rw [Std.ExtHashMap.getElem?_insert]
      simp only [beq_iff_eq, ne, ite_false]
    · change (b.erase ((c.dst.toNat + k) % 2 ^ 64))[addr]? = b[addr]?
      rw [Std.ExtHashMap.getElem?_erase]
      simp only [beq_iff_eq, ne, ite_false]
  have writes := fold_frame
    (fun acc (w : Word × List Silmaril.Process.Byte) => { acc with bytes := installWrapping acc.bytes w.1.toNat w.2 })
    addr eff.writes copied fun w hw m =>
      ⟨installWrapping_outside_mod _ _ _ _ (frame.writes w hw), fun _ => rfl⟩
  have protects := fold_frame applyProtection addr eff.protects written fun p hp m => by
    refine ⟨congrArg (fun b : ByteMemory => b.get? addr) (protectRange_bytes _ _ _ _), ?_⟩
    intro access
    have ho := frame.protects p hp
    have hi : ¬ (p.addr.toNat ≤ addr ∧ addr < p.addr.toNat + p.len.toNat) := by
      unfold outsideRange at ho
      omega
    simp [applyProtection, protectRange_permits, hi]
  exact unmaps.trans (zeros.trans (copies.trans (writes.trans protects)))

end Silmaril.Proofs.Process.LPS.LoaderMm
