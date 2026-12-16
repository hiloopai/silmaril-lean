module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc.Lifetime

/-! # Allocation invariants, lifetime, size and byte observations -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc

open Silmaril.X86.MemoryModel.Tso

theorem empty_valid : empty.table.Valid := by simp [Table.Valid, empty]

theorem safe_refl (s : Table) : s.SafeAfter s :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.safe_refl s

theorem safe_trans {s u v : Table} (h : s.SafeAfter u) (k : u.SafeAfter v) :
    s.SafeAfter v :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.safe_trans h k

theorem retire_safe (s : Heap) (b : Block) : s.table.SafeAfter (s.retire b).table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.retire_safe s b

theorem install_safe (s : Heap) (a : Layout) (n : Nat) (m : Mem)
    (room : s.table.room a n) : s.table.SafeAfter (s.install a n m).table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.install_safe s a n m room

theorem replace_safe (s : Heap) (old : Option Block) (n : Nat) (a : Layout) (z : Bool) :
    s.table.SafeAfter (replace s old n a z).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.replace_safe s old n a z

theorem resize_safe (s : Heap) (x : Ptr) (n : Nat) (a : Layout) :
    s.table.SafeAfter (resize s x n a).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.resize_safe s x n a

theorem release_safe (s : Heap) (x : Ptr) : s.table.SafeAfter (release s x).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.release_safe s x

theorem step_safe (s : Heap) (c : Choice) (op : Op) :
    s.table.SafeAfter (step s c op).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.step_safe s c op

theorem access_table (s : Heap) (u : Unwritten) (b : Byte) (a : Access) :
    (access u s b a).2.table = s.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.access_table s u b a

theorem calloc_safe (p : Policy) (s : Heap) (c : Choice) (a : ArraySize) :
    s.table.SafeAfter (calloc p s c a).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.calloc_safe p s c a

theorem checked_live {s : Heap} {r : Ref} {mode : Mode} {n : Nat} {b : Block}
    (h : s.check r mode n = .ok b) :
    b ∈ s.table.live ∧ b.generation = r.generation ∧ b.base = r.base ∧
    r.permits mode = true ∧ r.offset + n ≤ b.capacity ∧
    ((mode = .inspect ∨ mode = .release) → r.offset = 0) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.checked_live h

theorem retire_dead (s : Heap) (b : Block) (h : b.generation < s.table.next) :
    (s.retire b).table.Dead b.generation :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.retire_dead s b h

theorem dead_check (s : Heap) (r : Ref) (m : Mode) (n : Nat)
    (h : s.table.Dead r.generation) : s.check r m n = .error (.ub .stale) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.dead_check s r m n h

theorem freed_dead {s : Heap} {r : Ref} (v : s.table.Valid)
    (h : (release s (some r)).1 = .ok ()) :
    (release s (some r)).2.table.Dead r.generation :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.freed_dead v h

theorem resized_dead {s : Heap} {r r' : Ref} {n : Nat} {a : Layout} (v : s.table.Valid)
    (h : (resize s (some r) n a).1 = .ok (some r')) :
    (resize s (some r) n a).2.table.Dead r.generation :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.resized_dead v h

theorem resize_failure {s : Heap} {x : Ptr} {n : Nat} {a : Layout} (pos : 0 < n)
    (h : (resize s x n a).1 = .ok none) : (resize s x n a).2 = s :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.resize_failure pos h

theorem resize_zero (s : Heap) (x : Ptr) (a : Layout) :
    resize s x 0 a = ((release s x).1.map (fun _ => none), (release s x).2) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.resize_zero s x a

theorem replace_success {s : Heap} {old : Option Block} {n : Nat} {a : Layout} {z : Bool}
    {r : Ref} (h : (replace s old n a z).1 = .ok (some r)) :
    let rest := old.elim s s.retire
    rest.table.room a n ∧ r = (Block.mk a n rest.table.next).ref ∧
      (replace s old n a z).2 = rest.install a n (contents s.bytes old n z) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.replace_success h

theorem resize_bytes {s : Heap} {r r' : Ref} {n : Nat} {a : Layout} {b : Block}
    (hc : s.check r .release 0 = .ok b)
    (hs : (resize s (some r) n a).1 = .ok (some r')) (i : Nat) (hi : i < a.capacity) :
    (resize s (some r) n a).2.bytes (r'.address + i) =
      if i < min n b.capacity then s.bytes (r.address + i) else none :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.resize_bytes hc hs i hi

theorem select_allows (p : Policy) (n : Nat) (c : Choice) : p.Allows n (p.select n c) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.select_allows p n c

theorem allocation_profile {p : Policy} {s : Heap} {old : Option Block} {n : Nat}
    {c : Choice} {z : Bool} {r : Ref}
    (h : (replace s old n (p.select n c).layout z).1 = .ok (some r)) :
    0 < n ∧ n ≤ p.maxRequest ∧ p.alignment ∣ r.address ∧
      n ≤ (p.select n c).layout.capacity :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.allocation_profile h

theorem measure_bounds {s : Heap} {r : Ref} {b : Block} {c : Choice}
    (v : s.table.Valid) (hc : s.check r .inspect 0 = .ok b) :
    ∃ w, measure s (some r) c = .ok w ∧ w.toNat ≤ b.capacity ∧
      (c.rule ≠ .weak → b.requested ≤ w.toNat) ∧ (c.rule = .exact → w.toNat = b.capacity) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.measure_bounds v hc

theorem sqlite_size {s : Heap} {r : Ref} {b : Block} (c : Choice)
    (v : s.table.Valid) (hc : s.check r .inspect 0 = .ok b) :
    ∃ w, run .sqlite s c (.msize (some r)) = (.ok w, s) ∧
      w.toNat = b.capacity ∧ b.requested ≤ w.toNat :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.sqlite_size c v hc

theorem calloc_zeroed {p : Policy} {s : Heap} {c : Choice} {a : ArraySize} {r : Ref}
    (h : (calloc p s c a).1 = .ok (some r)) (i : Nat) (hi : i < scaled a) :
    (calloc p s c a).2.bytes (r.address + i) = some 0 :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.calloc_zeroed h i hi

theorem run_safe (p : Policy) (s : Heap) (c : Choice) (op : Op) :
    s.table.SafeAfter (run p s c op).2.table :=
  step_safe s _ op

theorem double_free {s : Heap} {r : Ref} (v : s.table.Valid)
    (h : (release s (some r)).1 = .ok ()) :
    (release (release s (some r)).2 (some r)).1 = .error (.ub .stale) := by
  have hd := dead_check _ r .release 0 (freed_dead v h)
  generalize (release s (some r)).2 = u at hd ⊢
  simp [release, hd]

theorem stale_load (s : Heap) (r : Ref) (u : Unwritten) (b : Byte)
    (hd : s.table.Dead r.generation) :
    access u s b (.load (some r)) = (.error (.ub .stale), s) := by
  simp [access, dead_check s r .read 1 hd]

theorem overlay_frame (m : Mem) (a : Layout) (data : Mem) (x : Nat)
    (h : x < a.base ∨ a.base + a.capacity ≤ x) : overlay m a data x = m x := by
  unfold overlay
  rw [ite_eq_right (by omega)]

theorem realloc_null (p : Policy) (s : Heap) (c : Choice) (n : BitVec 32) :
    run p s c (.realloc none n) = run p s c (.malloc n) := rfl

theorem realloc64_null (p : Policy) (s : Heap) (c : Choice) (n : BitVec 64) :
    run p s c (.realloc64 none n) = run p s c (.malloc64 n) := rfl

theorem nonpositive (p : Policy) (s : Heap) (c : Choice) (n : BitVec 32)
    (h : n.toInt ≤ 0) : run p s c (.malloc n) = (.ok none, s) := by
  have hn : n.toInt.toNat = 0 := by omega
  simp [run, step, resize, replace, hn]

theorem calloc_overflow (p : Policy) (s : Heap) (c : Choice) (a : ArraySize)
    (h : 2^64 ≤ scaled a) : calloc p s c a = (.error .overflow, s) :=
  ite_eq_left h

theorem install_check (s : Heap) (a : Layout) (n : Nat) (data : Mem) (m : Mode)
    (k : Nat) (h : k ≤ a.capacity) :
    let b := Block.mk a n s.table.next
    (s.install a n data).check b.ref m k = .ok b := by
  cases m <;> simp [Heap.install, Heap.check, Table.lookup, Block.ref, Ref.permits, h]

theorem replace_check {s : Heap} {old : Option Block} {n : Nat} {a : Layout} {z : Bool}
    {r : Ref} (h : (replace s old n a z).1 = .ok (some r)) (m : Mode) :
    (replace s old n a z).2.check r m n = .ok ⟨a, n, s.table.next⟩ := by
  obtain ⟨room, rfl, eq⟩ := replace_success h
  rw [eq, install_check _ _ _ _ _ _ room.1.2.2.1]
  cases old <;> rfl

end Silmaril.Machine.MemInterface.V2.Sail.Alloc
