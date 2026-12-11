module

public import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Relocate
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.CallEffects
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Replay

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Process (Memory Access Permissions addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines
open Silmaril.X86.Ext

structure NodeLoaded (c : Closure) (i : c.Index) (mem : Memory) : Prop where
  resident : (c.node i).image.Resident (c.node i).file (c.node i).base mem
  data : ∀ p ∈ (c.node i).image.loads, ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    (c.node i).image.writable p v = true → mem.bytes.get? ((c.node i).base.toNat + v) =
      some (relocatedByte (c.node i).file (c.node i).image (c.node i).base p v)
  slots : ∀ slot j, c.resolve i slot = some j →
    (c.slotAddress i slot).toNat + 8 ≤ addressLimit ∧
    ∀ k, k < 8 → let a := (c.slotAddress i slot).toNat + k
    c.InSpan i a ∧ mem.permits .read a = true ∧ mem.permits .write a = false ∧
      mem.bytes.get? a = (leBytes (c.node j).base 8)[k]?

private theorem slot_index {c : Closure} (valid : c.Valid) {i : c.Index} {slot : Nat} {j : c.Index}
    (h : c.resolve i slot = some j) : slot < (c.node i).image.header.nrefs := by
  have metadata : (c.node i).image.MetadataBounds := (valid.checked i).2.2.2.2.1
  rw [metadata.2.2.1, ← valid.edges i]
  by_contra hlen
  have none : (c.node i).targets[slot]? = none := List.getElem?_eq_none (by omega)
  simp [Closure.resolve, none] at h

private theorem relro_mapped {node : Node} (valid : node.image.Valid node.file)
    (nonempty : node.image.header.relroSize ≠ 0) :
    node.image.relro % 4096 = 0 ∧ node.image.mapped 6 node.image.relro node.image.header.relroSize := by
  have h := valid.2.2.2.2.2.2.2.2.2.1
  simp only [nonempty, ite_false] at h
  exact h.2

private theorem relro_multiple {node : Node} (valid : node.image.Valid node.file) :
    node.image.header.relroSize % 4096 = 0 :=
  valid.2.2.2.2.2.2.2.2.1

private theorem slot_bounds {c : Closure} {i : c.Index} (valid : c.Valid) {slot : Nat}
    (h : slot < (c.node i).image.header.nrefs) :
    (c.slotAddress i slot).toNat = (c.node i).base.toNat + (c.node i).image.slotAddr slot ∧
    contains (c.node i).image.relro (c.node i).image.header.relroSize ((c.node i).image.slotAddr slot) 8 ∧
    (c.node i).image.slotAddr 0 ≤ (c.node i).image.slotAddr slot ∧
    (c.node i).image.slotAddr slot + 8 ≤ (c.node i).image.slotAddr 0 + 8 * (c.node i).image.header.nrefs ∧
    (c.node i).image.slotAddr slot + 8 ≤ (c.node i).image.maxEnd := by
  have ne : (c.node i).image.header.nrefs ≠ 0 := by omega
  have slots := (valid.checked i).2.2.2.2.2.2.2.2.2.2.1
  simp only [ne, ite_false] at slots
  have ⟨lower, upper⟩ := slots.2.2
  have offset : (c.node i).image.slotAddr slot = (c.node i).image.slotAddr 0 + 8 * slot := by
    simp [Silmaril.Elf.Link.Storeld.Image.slotAddr]
  have present : (c.node i).image.header.relroSize ≠ 0 := by omega
  obtain ⟨_, p, hp, _, lo, hi⟩ := relro_mapped (valid.checked i) present
  have ph := (le_pageUp _).trans (load_end hp)
  have hb := valid.bounded i
  have le : (c.node i).image.slotAddr slot + 8 ≤ (c.node i).image.maxEnd := by omega
  exact ⟨offset_nat (by omega), ⟨by omega, by omega⟩, by omega, by omega, le⟩

private def slotOps (c : Closure) (i : c.Index) (xs : List Nat) : List Op :=
  xs.filterMap fun slot => do
    let j ← c.resolve i slot
    pure (Op.store (c.slotAddress i slot) (leBytes (c.node j).base 8))

private theorem slots_run {digest : DigestFn} {c : Closure} {i : c.Index} {xs : List Nat}
    {s out : State} {es : List SyscallEffect} (valid : c.Valid)
    (nodup : xs.Nodup) (small : ∀ x ∈ xs, x < (c.node i).image.header.nrefs)
    (trace : Run digest (slotOps c i xs) es s out) :
    (∀ e ∈ es, ∃ slot ∈ xs, EffectWithin e (c.slotAddress i slot).toNat ((c.slotAddress i slot).toNat + 8)) ∧
    (∀ a access, out.mem.permits access a = s.mem.permits access a) ∧
    ∀ slot ∈ xs, ∀ j, c.resolve i slot = some j → ∀ k, k < 8 →
      out.mem.bytes.get? ((c.slotAddress i slot).toNat + k) = (leBytes (c.node j).base 8)[k]? := by
  have bound := valid.bounded i
  induction xs generalizing s es with
  | nil =>
    cases trace
    exact ⟨by simp, fun _ _ => rfl, by simp⟩
  | cons slot xs ih =>
    have nd := List.nodup_cons.mp nodup
    have smaller : ∀ x ∈ xs, x < (c.node i).image.header.nrefs := fun x hx => small x (by simp [hx])
    cases h : c.resolve i slot with
    | none =>
      simp only [slotOps, List.filterMap_cons, h] at trace
      obtain ⟨within, permissions, bytes⟩ := ih nd.2 smaller trace
      refine ⟨?_, permissions, ?_⟩
      · intro e he
        obtain ⟨x, hx, scope⟩ := within e he
        exact ⟨x, by simp [hx], scope⟩
      · intro x hx j hj k hk
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [h] at hj
        · exact bytes x hx j hj k hk
    | some j =>
      simp only [slotOps, List.filterMap_cons, h, Option.pure_def] at trace
      cases trace with
      | cons first rest =>
        obtain ⟨within, permissions, bytes⟩ := ih nd.2 smaller rest
        cases first with
        | store write =>
          have same := (Memory.writeBytes_writesOnly write).1
          refine ⟨?_, (by simpa only [Memory.permits, same] using permissions), ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨slot, by simp, by simpa using within_store (c.slotAddress i slot) (leBytes (c.node j).base 8)⟩
            · obtain ⟨x, hx, scope⟩ := within e he
              exact ⟨x, by simp [hx], scope⟩
          · intro x hx t resolved k hk
            rcases List.mem_cons.mp hx with eq | hx
            · subst x
              rw [h] at resolved
              cases resolved
              have addr := slot_bounds valid (small slot (by simp))
              have unchanged := run_frame rest ((c.slotAddress i slot).toNat + k) (fun e he => by
                obtain ⟨y, hy, scope⟩ := within e he
                have hne : y ≠ slot := by rintro rfl; exact nd.1 hy
                have yAddr := slot_bounds valid (smaller y hy)
                have inside := yAddr.2.2.2.2
                have slotEq := addr.1
                have yEq := yAddr.1
                unfold Silmaril.Elf.Link.Storeld.Image.slotAddr at slotEq yEq
                exact scope.frame (by change _ ≤ 2 ^ 64; omega) (by omega))
              rw [unchanged.1, List.getElem?_eq_getElem (by simpa using hk)]
              exact Memory.writeBytes_get write k (by simpa using hk)
            · exact bytes x hx t resolved k hk

theorem finish_node {digest : DigestFn} {c : Closure} {i : c.Index}
    {s out : State} {es : List SyscallEffect} (valid : c.Valid)
    (mapped : ∀ p ∈ (c.node i).image.loads,
      SegmentPermissions s.mem (c.node i).base p ∧ SegmentBytes s.mem (c.node i).base (c.node i).file p)
    (trace : Run digest (finishNode c i) es s out) :
    (∀ e ∈ es, EffectWithin e (c.node i).base.toNat ((c.node i).base.toNat + (c.node i).image.maxEnd)) ∧
      NodeLoaded c i out.mem := by
  let relocs := (c.node i).image.relrTargets.map fun t => Op.relocate (atOffset (c.node i).base t) (c.node i).base
  let slots := slotOps c i (List.range (c.node i).image.header.nrefs)
  let relro := if (c.node i).image.header.relroSize = 0 then [] else
    [Op.syscall (.mprotect (atOffset (c.node i).base (c.node i).image.relro) (word (c.node i).image.header.relroSize) (zw PROT_READ)) 0]
  change Run digest (relocs ++ slots ++ relro) es s out at trace
  obtain ⟨beforeLockEffects, locks, beforeLock, rfl, beforeTrace, lockTrace⟩ := run_split (relocs ++ slots) trace
  obtain ⟨fixups, slotWrites, beforeSlots, rfl, fixupRun, slotRun⟩ := run_split relocs beforeTrace
  have checked := valid.checked i
  have bound := valid.bounded i
  obtain ⟨fixupScope, fixupPerms, relocated, code⟩ := relocate_targets checked bound
    (fun p hp => (mapped p hp).1) (fun p hp => (mapped p hp).2) fixupRun
  obtain ⟨slotsScope, slotsPerms, slotBytes⟩ := slots_run valid (List.nodup_range)
    (fun _ h => List.mem_range.mp h) slotRun
  have slotsSpan (e : SyscallEffect) (he : e ∈ slotWrites) :
      EffectWithin e (c.node i).base.toNat ((c.node i).base.toNat + (c.node i).image.maxEnd) := by
    obtain ⟨n, hn, h⟩ := slotsScope e he
    have ⟨a, _, _, _, b⟩ := slot_bounds valid (List.mem_range.mp hn)
    exact h.mono (by omega) (by omega)
  have untouchedBySlots {v : Nat} (hv : ¬ (c.node i).image.inSlots v) :
      SameMemoryAt beforeSlots.mem beforeLock.mem ((c.node i).base.toNat + v) := by
    apply run_frame slotRun
    intro e he
    obtain ⟨n, hn, h⟩ := slotsScope e he
    have ⟨a, _, lo, hi, b⟩ := slot_bounds valid (List.mem_range.mp hn)
    unfold Silmaril.Elf.Link.Storeld.Image.inSlots at hv
    exact h.frame (by change _ ≤ 2 ^ 64; omega) (by omega)
  have clearCode (p : Phdr) (hp : p ∈ (c.node i).image.loads) (flags : p.flags = 5)
      (v : Nat) (lo : p.vaddr ≤ v) (hi : v < p.vaddr + p.memsz) :
      (c.node i).image.inRelro v = false := by
    by_contra h
    have inRelro : (c.node i).image.inRelro v = true := Bool.eq_true_of_not_eq_false h
    have hv : (c.node i).image.relro ≤ v ∧ v < (c.node i).image.relro + (c.node i).image.header.relroSize := of_decide_eq_true inRelro
    have ne : (c.node i).image.header.relroSize ≠ 0 := by omega
    obtain ⟨_, q, hq, qflag, qlo, qhi⟩ := relro_mapped checked ne
    have different : p ≠ q := by rintro rfl; omega
    have gap := load_word_outside checked.2.1 hp hq different
    have := pageDown_le p.vaddr
    have := pageDown_le q.vaddr
    have := le_pageUp (p.vaddr + p.memsz)
    have := le_pageUp (q.vaddr + q.memsz)
    unfold loadPagesApart at gap
    omega
  have slotOut {v : Nat} (hv : (c.node i).image.inRelro v = false) : ¬ (c.node i).image.inSlots v := by
    intro inside
    obtain ⟨lo, hi⟩ := inside
    have h : (v - (c.node i).image.slotAddr 0) / 8 < (c.node i).image.header.nrefs := by omega
    have slot := (slot_bounds valid h).2.1
    unfold contains Silmaril.Elf.Link.Storeld.Image.slotAddr at slot
    have : (c.node i).image.relro ≤ v ∧ v < (c.node i).image.relro + (c.node i).image.header.relroSize := by
      unfold Silmaril.Elf.Link.Storeld.Image.slotAddr at lo hi h
      omega
    simp [Silmaril.Elf.Link.Storeld.Image.inRelro, this] at hv
  have lockFacts :
      (∀ e ∈ locks, EffectWithin e (c.node i).base.toNat ((c.node i).base.toNat + (c.node i).image.maxEnd)) ∧
      (∀ a, out.mem.bytes.get? a = beforeLock.mem.bytes.get? a) ∧
      ∀ access v, out.mem.permits access ((c.node i).base.toNat + v) =
        if (c.node i).image.inRelro v then access == .read else beforeLock.mem.permits access ((c.node i).base.toNat + v) := by
    by_cases no : (c.node i).image.header.relroSize = 0
    · simp only [relro, no, ite_true] at lockTrace
      cases lockTrace
      refine ⟨by simp, fun _ => rfl, ?_⟩
      intro access v
      simp [Silmaril.Elf.Link.Storeld.Image.inRelro, no]
    have ⟨al, p, hp, _, lo, hi⟩ := relro_mapped checked no
    have pEnd := (le_pageUp _).trans (load_end hp)
    have im64 := checked.2.2.1
    have off : (atOffset (c.node i).base (c.node i).image.relro).toNat = (c.node i).base.toNat + (c.node i).image.relro := offset_nat (by omega)
    have len : (word (c.node i).image.header.relroSize).toNat = (c.node i).image.header.relroSize := word_nat (by omega)
    have align : mmapOffAlignedB (atOffset (c.node i).base (c.node i).image.relro) = true := by
      have baseAlign : (c.node i).base.toNat % 4096 = 0 := valid.aligned i
      apply beq_iff_eq.mpr
      unfold uns Silmaril.Process.LPS.pageSize
      rw [off]
      omega
    have nz : wIs0 (word (c.node i).image.header.relroSize) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have eq : word (c.node i).image.header.relroSize = 0 := beq_iff_eq.mp h
      have eq0 : (word (c.node i).image.header.relroSize).toNat = 0 := congrArg BitVec.toNat eq
      exact no (len.symm.trans eq0)
    have round := round_aligned (by omega : (c.node i).image.header.relroSize < 2 ^ 64) (relro_multiple checked)
    have hiEnd : (atOffset (c.node i).base (c.node i).image.relro).toNat + (word (c.node i).image.header.relroSize).toNat ≤ addressLimit := by
      change _ ≤ 2 ^ 64
      rw [off, len]
      omega
    simp only [relro, no, ite_false] at lockTrace
    obtain ⟨e, rfl, step⟩ := run_one lockTrace
    cases step with
    | syscall ok ret positive =>
      have eq := protection align nz ok (by rwa [ret])
      rw [round] at eq
      subst e
      have within := within_protect (atOffset (c.node i).base (c.node i).image.relro) (word (c.node i).image.header.relroSize) (zw PROT_READ)
      refine ⟨?_, ?_, ?_⟩
      · intro e h
        simp only [List.mem_singleton] at h
        subst e
        exact within.mono (by rw [off]; omega) (by rw [off, len]; omega)
      · intro a
        rw [effect_bytes _ _ _ (within.linear hiEnd)]
        rfl
      · intro access v
        cases h : (c.node i).image.inRelro v with
        | false =>
          have outside : v < (c.node i).image.relro ∨ (c.node i).image.relro + (c.node i).image.header.relroSize ≤ v := by
            unfold Silmaril.Elf.Link.Storeld.Image.inRelro at h
            simp only [decide_eq_false_iff_not] at h
            omega
          simp only [Bool.false_eq_true, ite_false]
          exact (applyMemoryEffect_frame _ _ _ (within.frame hiEnd (by rw [off, len]; omega))).2 access
        | true =>
          have hv : (c.node i).image.relro ≤ v ∧ v < (c.node i).image.relro + (c.node i).image.header.relroSize := of_decide_eq_true h
          have eq : (c.node i).base.toNat + v = (atOffset (c.node i).base (c.node i).image.relro).toNat + (v - (c.node i).image.relro) := by
            rw [off]
            omega
          simp only [ite_true]
          rw [eq, protected_permissions hiEnd (by rw [len]; omega) access]
          cases access <;> rfl
  have outPerms (p : Phdr) (hp : p ∈ (c.node i).image.loads) (v : Nat)
      (lo : p.vaddr ≤ v) (hi : v < p.vaddr + p.memsz) :
      out.mem.permits .read ((c.node i).base.toNat + v) = true ∧
      out.mem.permits .write ((c.node i).base.toNat + v) = (c.node i).image.writable p v ∧
      out.mem.permits .execute ((c.node i).base.toNat + v) = (p.flags == 5) := by
    have base := (mapped p hp).1 v lo hi
    have perms (access : Access) : beforeLock.mem.permits access ((c.node i).base.toNat + v) =
        s.mem.permits access ((c.node i).base.toNat + v) := by rw [slotsPerms, fixupPerms]
    have lock := lockFacts.2.2
    have rx : p.flags = 5 → (c.node i).image.inRelro v = false := fun flags => clearCode p hp flags v lo hi
    cases h : (c.node i).image.inRelro v with
    | false =>
      rw [lock, lock, lock]
      simpa [h, perms, Silmaril.Elf.Link.Storeld.Image.writable] using base
    | true =>
      have flags : p.flags ≠ 5 := by intro eq; rw [h] at rx; exact Bool.noConfusion (rx eq)
      rw [lock, lock, lock]
      simp [h, flags, Silmaril.Elf.Link.Storeld.Image.writable]
  have finishBytes {v : Nat} (hv : ¬ (c.node i).image.inSlots v) :
      out.mem.bytes.get? ((c.node i).base.toNat + v) = beforeSlots.mem.bytes.get? ((c.node i).base.toNat + v) :=
    (lockFacts.2.1 _).trans (untouchedBySlots hv).1
  refine ⟨?_, ⟨⟨?_, outPerms, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (fixupScope e) (slotsSpan e)
    · exact lockFacts.1 e he
  · intro p hp
    have := (le_pageUp _).trans (load_end hp)
    omega
  · intro p hp flags v lo hi
    exact (finishBytes (slotOut (clearCode p hp flags v lo hi))).trans (code p hp flags v lo hi)
  · intro p hp _ v lo hi _ hv
    exact (finishBytes hv).trans (relocated p hp v lo hi)
  · intro p hp v lo hi hv
    have h : (c.node i).image.inRelro v = false := by
      cases h : (c.node i).image.inRelro v with
      | false => rfl
      | true => simp [Silmaril.Elf.Link.Storeld.Image.writable, h] at hv
    exact (finishBytes (slotOut h)).trans (relocated p hp v lo hi)
  · intro slot j h
    have index := slot_index valid h
    have ⟨addr, ⟨rlo, rhi⟩, _, _, hi⟩ := slot_bounds valid index
    refine ⟨by rw [addr]; change _ ≤ 2 ^ 64; omega, ?_⟩
    intro k hk
    let v := (c.node i).image.slotAddr slot + k
    have eq : (c.slotAddress i slot).toNat + k = (c.node i).base.toNat + v := by simp only [addr, v, Nat.add_assoc]
    have hrelro : (c.node i).image.inRelro v = true := by unfold Silmaril.Elf.Link.Storeld.Image.inRelro; exact decide_eq_true (by omega)
    have span : c.InSpan i ((c.node i).base.toNat + v) := by unfold Closure.InSpan; omega
    rw [eq]
    refine ⟨span, ?_, ?_, ?_⟩
    · rw [lockFacts.2.2, hrelro]; rfl
    · rw [lockFacts.2.2, hrelro]; rfl
    · rw [lockFacts.2.1, ← eq]
      exact slotBytes slot (List.mem_range.mpr index) j h k hk

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
