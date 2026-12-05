module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
public import Silmaril.Process.LPS.LoaderMm.Thms
import Silmaril.Process.LPS.Machines.ProcessMemorySupport

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (Access ByteMemory Memory Permissions Region addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

private theorem fold_observe {α β γ : Type} (observe : α → β)
    (step : α → γ → α) (view : β → γ → β) (xs : List γ) (init : α)
    (h : ∀ x ∈ xs, ∀ s, observe (step s x) = view (observe s) x) :
    observe (xs.foldl step init) = xs.foldl view (observe init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x (by simp)]

private theorem fold_keep {α β : Type} (xs : List α) (b : β) :
    xs.foldl (fun acc _ => acc) b = b := by
  induction xs <;> simp_all

private theorem erase_range (bytes : ByteMemory) (base addr : Nat) (xs : List Nat)
    (nowrap : ∀ k ∈ xs, base + k < addressLimit) :
    (xs.foldl (fun b k => b.erase ((base + k) % 2 ^ 64)) bytes).get? addr =
      if addr ∈ xs.map (base + ·) then none else bytes.get? addr := by
  induction xs generalizing bytes with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun k hk => nowrap k (by simp [hk]))]
    have small : base + x < 2 ^ 64 := nowrap x (by simp)
    rw [Nat.mod_eq_of_lt small]
    change (if addr ∈ xs.map (base + ·) then none else (bytes.erase (base + x))[addr]?) = _
    rw [Std.ExtHashMap.getElem?_erase]
    by_cases h : addr ∈ xs.map (base + ·)
    · simp [h]
    · by_cases eq : base + x = addr
      · subst addr
        simp [h]
      · simp [h, eq, Ne.symm eq]

private theorem unmap_get (mem : Memory) (base n addr : Nat)
    (nowrap : base + n ≤ addressLimit) :
    (unmapRange mem base n).bytes.get? addr = overwriteAt base n addr none (mem.bytes.get? addr) := by
  unfold unmapRange
  rw [erase_range _ _ _ _ (fun k hk => by
    have := List.mem_range.mp hk
    unfold addressLimit at *
    omega)]
  have eq : addr ∈ (List.range n).map (base + ·) ↔ base ≤ addr ∧ addr < base + n := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro h
      exact ⟨addr - base, by omega, by omega⟩
  simp [overwriteAt, inside, eq]

private theorem zero_get (mem : Memory) (base n addr : Nat)
    (nowrap : base + n ≤ addressLimit) :
    (zeroRange mem base n).bytes.get? addr = overwriteAt base n addr (some 0) (mem.bytes.get? addr) := by
  unfold zeroRange overwriteAt inside
  rw [installWrapping_get_ite _ _ _ _ (by simpa only [List.length_replicate, addressLimit] using nowrap)]
  simp only [List.length_replicate, decide_eq_true_eq]
  split
  · rw [List.getElem?_replicate_of_lt (by omega)]
  · rfl

private theorem unmap_permits (mem : Memory) (base n addr : Nat) (access : Access) :
    (unmapRange mem base n).permits access addr =
      overwriteAt base n addr false (mem.permits access addr) := by
  simp only [unmapRange, Memory.permits, subtract_regions_permissions, overwriteAt, inside,
    decide_eq_true_eq]
  split
  · have h : ¬ outsideRange base n addr := by unfold outsideRange; omega
    simp [h]
  · have h : outsideRange base n addr := by unfold outsideRange; omega
    simp [h]

private theorem zero_permits (mem : Memory) (base n addr : Nat) (access : Access) :
    (zeroRange mem base n).permits access addr =
      overwriteAt base n addr (access != .execute) (mem.permits access addr) := by
  simp only [zeroRange, Memory.permits, List.any_cons, subtract_regions_permissions, overwriteAt,
    inside, decide_eq_true_eq]
  change (decide (base ≤ addr ∧ addr < base + n) && _ ||
    decide (outsideRange base n addr) && _) = _
  split
  · rename_i hi
    have ho : ¬ outsideRange base n addr := by unfold outsideRange; omega
    cases access <;> simp [hi, ho, Permissions.allows]
  · rename_i hi
    have ho : outsideRange base n addr := by unfold outsideRange; omega
    simp [hi, ho]

theorem effect_bytes (mem : Memory) (e : SyscallEffect) (addr : Nat) (h : LinearEffect e) :
    (applyMemoryEffect mem e).bytes.get? addr = byteEffect e addr (mem.bytes.get? addr) := by
  let unm := fun (s : Memory) (u : Word × Word) => unmapRange s u.1.toNat u.2.toNat
  let zero := fun (s : Memory) (z : Word × Word) => zeroRange s z.1.toNat z.2.toNat
  let write := fun (s : Memory) (w : Word × List Byte) =>
    { s with bytes := installWrapping s.bytes w.1.toNat w.2 }
  let observe := fun s : Memory => s.bytes.get? addr
  simp only [applyMemoryEffect, applyReferenceMemoryEffect, h.copies, List.foldl_nil, byteEffect]
  change observe (List.foldl applyProtection
    (List.foldl write (List.foldl zero (List.foldl unm mem e.unmaps) e.zeros) e.writes) e.protects) = _
  rw [fold_observe observe applyProtection (fun b _ => b) _ _ (by
    intro p _ s
    simp [observe, applyProtection])]
  rw [fold_keep]
  rw [fold_observe observe write
      (fun b w => overwriteAt w.1.toNat w.2.length addr w.2[addr - w.1.toNat]? b)
      _ _ (fun w hw s => by
      simpa only [observe, write, overwriteAt, inside, decide_eq_true_eq] using
        installWrapping_get_ite s.bytes w.1.toNat w.2 addr (h.writes w hw)),
    fold_observe observe zero (fun b z => overwriteAt z.1.toNat z.2.toNat addr (some 0) b)
      _ _ (fun z hz s => zero_get s _ _ addr (h.zeros z hz)),
    fold_observe observe unm (fun b u => overwriteAt u.1.toNat u.2.toNat addr none b)
      _ _ (fun u hu s => unmap_get s _ _ addr (h.unmaps u hu))]

theorem effect_permissions (mem : Memory) (e : SyscallEffect) (access : Access) (addr : Nat)
    (h : LinearEffect e) :
    (applyMemoryEffect mem e).permits access addr =
      permissionsEffect e access addr (mem.permits access addr) := by
  let unm := fun (s : Memory) (u : Word × Word) => unmapRange s u.1.toNat u.2.toNat
  let zero := fun (s : Memory) (z : Word × Word) => zeroRange s z.1.toNat z.2.toNat
  let write := fun (s : Memory) (w : Word × List Byte) =>
    { s with bytes := installWrapping s.bytes w.1.toNat w.2 }
  let observe := fun s : Memory => s.permits access addr
  simp only [applyMemoryEffect, applyReferenceMemoryEffect, h.copies, List.foldl_nil, permissionsEffect]
  change observe (List.foldl applyProtection
    (List.foldl write (List.foldl zero (List.foldl unm mem e.unmaps) e.zeros) e.writes) e.protects) = _
  rw [fold_observe observe applyProtection
      (fun b p => overwriteAt p.addr.toNat p.len.toNat addr
        ((⟨p.read, p.write, p.exec⟩ : Permissions).allows access) b)
      _ _ (fun p _ s => by
      simpa only [observe, applyProtection, overwriteAt, inside, decide_eq_true_eq] using
        protectRange_permits s p.addr.toNat p.len.toNat addr ⟨p.read, p.write, p.exec⟩ access),
    fold_observe observe write (fun b _ => b) _ _ (fun _ _ _ => rfl), fold_keep,
    fold_observe observe zero (fun b z => overwriteAt z.1.toNat z.2.toNat addr (access != .execute) b)
      _ _ (fun z _ s => zero_permits s z.1.toNat z.2.toNat addr access),
    fold_observe observe unm (fun b u => overwriteAt u.1.toNat u.2.toNat addr false b)
      _ _ (fun u _ s => unmap_permits s u.1.toNat u.2.toNat addr access)]

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
