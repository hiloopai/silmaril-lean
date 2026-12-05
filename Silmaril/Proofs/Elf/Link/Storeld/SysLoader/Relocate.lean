module

public import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.MapLoad
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout
import Silmaril.X86.Ext.Store

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Process (Access Memory addressLimit)
open Silmaril.Process.LPS
open Silmaril.X86.Ext
open Silmaril.Machine.LittleEndian (wordByte)

private def relocationWord (node : Node) (p : Phdr) (target count : Nat) : Word :=
  BitVec.ofNat 64 (leValue (List.ofFn fun k : Fin 8 => fileByte node.file p (target + k))) +
    node.base * word count

private def relocationAt (node : Node) (v : Nat) : Option Nat :=
  node.image.relrTargets.find? fun target => decide (target ≤ v ∧ v < target + 8)

private def currentByte (node : Node) (p : Phdr) (done : List Nat) (v : Nat) : Byte :=
  match relocationAt node v with
  | none => fileByte node.file p v
  | some target => wordByte (relocationWord node p target (done.count target)) (v - target)

private theorem target_hit {node : Node} {v target : Nat}
    (h : relocationAt node v = some target) :
    target ∈ node.image.relrTargets ∧ target ≤ v ∧ v < target + 8 :=
  by
  unfold relocationAt at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun a => decide (a ≤ v ∧ v < a + 8)) h)⟩

private theorem find_target {node : Node} {target k : Nat}
    (align : ∀ t ∈ node.image.relrTargets, t % 8 = 0)
    (member : target ∈ node.image.relrTargets) (hk : k < 8) :
    relocationAt node (target + k) = some target := by
  cases h : relocationAt node (target + k) with
  | none =>
    have := (List.find?_eq_none.mp h) target member
    exact (this (by simp; omega)).elim
  | some t =>
    have ⟨mem, lo, hi⟩ := target_hit h
    have := align target member
    have := align t mem
    congr 1
    omega

private theorem leBytes_get (w : Word) (k n : Nat) (h : k < (leBytes w n).length) :
    (leBytes w n)[k] = wordByte w k :=
  List.getElem_ofFn (f := fun i : Fin n => wordByte w i) h

private theorem currentByte_initial (node : Node) (p : Phdr) (v : Nat) :
    currentByte node p [] v = fileByte node.file p v := by
  cases h : relocationAt node v with
  | none => simp [currentByte, h]
  | some target =>
    have ⟨_, lo, hi⟩ := target_hit h
    have hk : v - target < 8 := by omega
    let bytes := List.ofFn fun k : Fin 8 => fileByte node.file p (target + k)
    have len : bytes.length = 8 := by simp [bytes]
    have index : v - target < bytes.length := by omega
    have decode := leBytes_leValue bytes (by omega)
    have eq := congrArg (fun xs : List Byte => xs[v - target]?) decode
    simp only [len] at eq
    change (leBytes (BitVec.ofNat 64 (leValue bytes)) 8)[v - target]? = _ at eq
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem?_eq_getElem index] at eq
    have eq0 := Option.some.inj eq
    rw [leBytes_get] at eq0
    have get : bytes[v - target] = fileByte node.file p v := by
      have get := List.getElem_ofFn (f := fun k : Fin 8 => fileByte node.file p (target + k)) index
      simpa only [show target + (v - target) = v by omega] using get
    simp only [currentByte, h, relocationWord, List.count_nil, word, BitVec.mul_zero, BitVec.add_zero]
    exact eq0.trans get

private theorem nextWord (node : Node) (p : Phdr) (target count : Nat) :
    relocationWord node p target (count + 1) = relocationWord node p target count + node.base := by
  unfold relocationWord word
  rw [← BitVec.ofNat_add_ofNat, BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

private theorem target_load_unique {node : Node} {p q : Phdr} {v : Nat}
    (pair : node.image.loads.Pairwise loadPagesApart) (hp : p ∈ node.image.loads)
    (hq : q ∈ node.image.loads) (pLo : p.vaddr ≤ v) (pHi : v < p.vaddr + p.memsz)
    (qLo : q.vaddr ≤ v) (qHi : v < q.vaddr + q.memsz) : p = q := by
  by_contra ne
  have hd := load_word_outside pair hp hq ne
  have := pageDown_le p.vaddr
  have := pageDown_le q.vaddr
  have := le_pageUp (p.vaddr + p.memsz)
  have := le_pageUp (q.vaddr + q.memsz)
  unfold loadPagesApart at hd
  omega

theorem relocate_targets {digest : DigestFn} {node : Node} {s out : State} {es : List SyscallEffect}
    (valid : node.image.Valid node.file) (bound : node.base.toNat + node.image.maxEnd ≤ addressLimit)
    (perms : ∀ p ∈ node.image.loads, SegmentPermissions s.mem node.base p)
    (bytes : ∀ p ∈ node.image.loads, SegmentBytes s.mem node.base node.file p)
    (trace : Run digest (node.image.relrTargets.map fun t => Op.relocate (atOffset node.base t) node.base)
      es s out) :
    (∀ e ∈ es, EffectWithin e node.base.toNat (node.base.toNat + node.image.maxEnd)) ∧
    (∀ a access, out.mem.permits access a = s.mem.permits access a) ∧
    (∀ p ∈ node.image.loads, ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
      out.mem.bytes.get? (node.base.toNat + v) = some (relocatedByte node.file node.image node.base p v)) ∧
    ∀ p ∈ node.image.loads, p.flags = 5 → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
      out.mem.bytes.get? (node.base.toNat + v) = some (fileByte node.file p v) := by
  have targetValid : ∀ t ∈ node.image.relrTargets, t % 8 = 0 ∧ node.image.mapped 6 t 8 := by
    intro t ht
    have h := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
    exact ⟨h.1, h.2.1⟩
  have align := fun t ht => (targetValid t ht).1
  have walk (todo : List Nat) (included : ∀ t ∈ todo, t ∈ node.image.relrTargets)
      (done : List Nat) (before after : State) (effects : List SyscallEffect)
      (oldPerm : ∀ p ∈ node.image.loads, SegmentPermissions before.mem node.base p)
      (oldByte : ∀ p ∈ node.image.loads, ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
        before.mem.bytes.get? (node.base.toNat + v) = some (currentByte node p done v))
      (run : Run digest (todo.map fun t => Op.relocate (atOffset node.base t) node.base) effects before after) :
      (∀ e ∈ effects, EffectWithin e node.base.toNat (node.base.toNat + node.image.maxEnd)) ∧
      (∀ a access, after.mem.permits access a = before.mem.permits access a) ∧
      ∀ p ∈ node.image.loads, ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
        after.mem.bytes.get? (node.base.toNat + v) = some (currentByte node p (done ++ todo) v) := by
    induction todo generalizing done before effects with
    | nil =>
      simp only [List.map_nil] at run
      cases run
      exact ⟨by simp, fun _ _ => rfl, by simpa using oldByte⟩
    | cons target todo ih =>
      have member : target ∈ node.image.relrTargets := included _ (by simp)
      obtain ⟨q, hq, _, qlo, qhi⟩ := (targetValid target member).2
      have qbound := (le_pageUp _).trans (load_end hq)
      have addr : (atOffset node.base target).toNat = node.base.toNat + target :=
        offset_nat (by change node.base.toNat + node.image.maxEnd ≤ 2 ^ 64 at bound; omega)
      simp only [List.map_cons] at run
      cases run with
      | cons step rest =>
        cases step with
        | relocate read write =>
          rename_i relocatedMem
          let w := relocationWord node q target (done.count target)
          have expected : before.mem.readBytes (atOffset node.base target).toNat 8 =
              some (leBytes w 8) := by
            rw [← length_leBytes w 8]
            apply Memory.readWith_eq
            · rw [Memory.Permitted, Memory.checkSpan_iff, length_leBytes, addr]
              exact ⟨by omega, by omega, fun k hk => by
                rw [Nat.add_assoc]
                exact (oldPerm q hq (target + k) (by omega) (by omega)).1⟩
            · intro k hk
              have hk' : k < 8 := by simpa using hk
              rw [addr, Nat.add_assoc, oldByte q hq (target + k) (by omega) (by omega)]
              simp only [currentByte, find_target align member hk', Nat.add_sub_cancel_left, Option.some.injEq]
              exact (leBytes_get w k 8 hk).symm
          rw [expected] at read
          cases read
          have val : BitVec.ofNat 64 (leValue (leBytes w 8)) = w := by
            apply BitVec.eq_of_toNat_eq
            rw [leValue_leBytes]
            simp [Nat.mod_eq_of_lt w.isLt]
          rw [val] at write
          have changed := Memory.writeBytes_writesOnly write
          have samePerm (a : Nat) (access : Access) : relocatedMem.permits access a = before.mem.permits access a := by
            unfold Memory.permits
            rw [changed.1]
          have updated (p : Phdr) (hp : p ∈ node.image.loads) (v : Nat)
              (lower : p.vaddr ≤ v) (upper : v < p.vaddr + p.memsz) :
              relocatedMem.bytes.get? (node.base.toNat + v) = some (currentByte node p (done ++ [target]) v) := by
            by_cases hit : target ≤ v ∧ v < target + 8
            · have eq : p = q := target_load_unique valid.2.1 hp hq lower upper (by omega) (by omega)
              subst p
              have idx : v - target < (leBytes (w + node.base) 8).length := by
                simp only [length_leBytes]; omega
              have h := Memory.writeBytes_get write (v - target) idx
              rw [addr, show node.base.toNat + target + (v - target) = node.base.toNat + v by omega] at h
              have targetEq := find_target align member (k := v - target) (by omega)
              rw [show target + (v - target) = v by omega] at targetEq
              simp only [currentByte, targetEq, List.count_append, List.count_cons_self,
                List.count_nil, Nat.zero_add, nextWord]
              rw [leBytes_get] at h
              exact h
            · rw [changed.2 _ (by rw [addr, length_leBytes]; omega), oldByte p hp v lower upper]
              unfold currentByte
              cases found : relocationAt node v with
              | none => rfl
              | some t =>
                have h := (target_hit found).2
                have ne : target ≠ t := by rintro rfl; exact hit h
                simp [List.count_append, ne]
          obtain ⟨restWithin, restPerm, restByte⟩ :=
            ih (fun t ht => included _ (by simp [ht])) (done ++ [target]) _ _ (fun p hp v lo hi => by
              have h := oldPerm p hp v lo hi
              simpa only [samePerm] using h) updated rest
          refine ⟨?_, fun a acc => (restPerm a acc).trans (samePerm a acc), ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · apply (within_store _ _).mono
              · simp [addr]
              · rw [addr, length_leBytes]; omega
            · exact restWithin e he
          · simpa only [List.append_assoc, List.singleton_append] using restByte
  obtain ⟨within, permissions, relocated⟩ :=
    walk _ (fun _ h => h) [] s out es perms (fun p hp v lo hi => by
      rw [currentByte_initial]; exact bytes p hp v lo hi) trace
  refine ⟨within, permissions, relocated, ?_⟩
  intro p hp flags v lo hi
  have h := relocated p hp v lo hi
  change out.mem.bytes.get? (node.base.toNat + v) = some (currentByte node p node.image.relrTargets v) at h
  cases found : relocationAt node v with
  | none => simpa [currentByte, found] using h
  | some t =>
    obtain ⟨q, hq, flags', qlo, qhi⟩ := (targetValid t (target_hit found).1).2
    have hit := (target_hit found).2
    have eq := target_load_unique valid.2.1 hp hq lo hi (by omega) (by omega)
    subst q
    omega

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
