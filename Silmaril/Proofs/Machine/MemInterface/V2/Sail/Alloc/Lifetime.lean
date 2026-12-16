module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Defs

/-! # Preservation of allocation metadata and retirement -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc

open Silmaril.Machine.MemInterface.V2.Sail.Alloc
open Silmaril.X86.MemoryModel.Tso

theorem safe_refl (s : Table) : s.SafeAfter s :=
  ⟨id, fun _ => id⟩

theorem safe_trans {s u v : Table} (h : s.SafeAfter u) (k : u.SafeAfter v) :
    s.SafeAfter v :=
  ⟨fun a => k.1 (h.1 a), fun g a => k.2 g (h.2 g a)⟩

theorem retire_safe (s : Heap) (b : Block) : s.table.SafeAfter (s.retire b).table := by
  constructor
  · intro h
    exact ⟨fun c hc => h.1 c (List.mem_filter.mp hc).1, List.Pairwise.filter _ h.2⟩
  · intro g h
    exact ⟨h.1, fun c hc => h.2 c (List.mem_filter.mp hc).1⟩

theorem install_safe (s : Heap) (a : Layout) (n : Nat) (m : Mem)
    (room : s.table.room a n) : s.table.SafeAfter (s.install a n m).table := by
  constructor
  · intro h
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h.2⟩⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨room.1, Nat.lt_succ_self _⟩
      · exact ⟨(h.1 c hc).1, Nat.lt_succ_of_lt (h.1 c hc).2⟩
    · intro c hc
      exact ⟨room.2 c hc, (h.1 c hc).2⟩
  · intro g h
    refine ⟨Nat.lt_succ_of_lt h.1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.ne_of_gt h.1
    · exact h.2 c hc

theorem replace_safe (s : Heap) (old : Option Block) (n : Nat) (a : Layout) (z : Bool) :
    s.table.SafeAfter (replace s old n a z).2.table := by
  have rest : s.table.SafeAfter (old.elim s s.retire).table := by
    cases old with
    | none => exact safe_refl _
    | some b => exact retire_safe s b
  unfold replace
  dsimp only
  split
  · exact rest
  split
  · exact safe_trans rest (install_safe _ _ _ _ ‹_›)
  · exact safe_refl _

theorem resize_safe (s : Heap) (x : Ptr) (n : Nat) (a : Layout) :
    s.table.SafeAfter (resize s x n a).2.table := by
  cases x with
  | none => exact replace_safe s none n a false
  | some r =>
    simp only [resize]
    split
    · exact safe_refl _
    · exact replace_safe s _ n a false

theorem release_safe (s : Heap) (x : Ptr) : s.table.SafeAfter (release s x).2.table := by
  cases x with
  | none => exact safe_refl _
  | some r =>
    simp only [release]
    split
    · exact safe_refl _
    · exact retire_safe s _

theorem step_safe (s : Heap) (c : Choice) (op : Op) :
    s.table.SafeAfter (step s c op).2.table := by
  cases op <;> first
    | apply resize_safe
    | apply release_safe
    | exact safe_refl _

theorem access_table (s : Heap) (u : Unwritten) (b : Byte) (a : Access) :
    (access u s b a).2.table = s.table := by
  cases a with
  | load x =>
    cases x <;> simp only [access]
    split <;> first | rfl | (split <;> cases u <;> rfl)
  | store x v =>
    cases x <;> simp only [access]
    split <;> rfl

theorem calloc_safe (p : Policy) (s : Heap) (c : Choice) (a : ArraySize) :
    s.table.SafeAfter (calloc p s c a).2.table := by
  unfold calloc
  split
  · exact safe_refl _
  · exact replace_safe s none _ _ true

theorem checked_live {s : Heap} {r : Ref} {mode : Mode} {n : Nat} {b : Block}
    (h : s.check r mode n = .ok b) :
    b ∈ s.table.live ∧ b.generation = r.generation ∧ b.base = r.base ∧
    r.permits mode = true ∧ r.offset + n ≤ b.capacity ∧
    ((mode = .inspect ∨ mode = .release) → r.offset = 0) := by
  unfold Heap.check at h
  split at h
  · contradiction
  rename_i found hl
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  have hm := List.mem_of_find?_eq_some hl
  have hp := List.find?_some hl
  simp only [decide_eq_true_eq] at hp
  grind

theorem retire_dead (s : Heap) (b : Block) (h : b.generation < s.table.next) :
    (s.retire b).table.Dead b.generation := by
  refine ⟨h, fun c hc => ?_⟩
  simpa using (List.mem_filter.mp hc).2

theorem dead_check (s : Heap) (r : Ref) (m : Mode) (n : Nat)
    (h : s.table.Dead r.generation) : s.check r m n = .error (.ub .stale) := by
  have hl : s.table.lookup r = none := List.find?_eq_none.mpr fun b hb eq =>
    h.2 b hb (of_decide_eq_true eq).1
  simp [Heap.check, hl]

theorem freed_dead {s : Heap} {r : Ref} (v : s.table.Valid)
    (h : (release s (some r)).1 = .ok ()) :
    (release s (some r)).2.table.Dead r.generation := by
  cases hc : s.check r .release 0 with
  | error e => simp [release, hc] at h
  | ok b =>
    obtain ⟨hm, he, _⟩ := checked_live hc
    simpa [release, hc, he] using retire_dead s b (v.1 b hm).2

theorem resized_dead {s : Heap} {r r' : Ref} {n : Nat} {a : Layout} (v : s.table.Valid)
    (h : (resize s (some r) n a).1 = .ok (some r')) :
    (resize s (some r) n a).2.table.Dead r.generation := by
  cases hc : s.check r .release 0 with
  | error e => simp [resize, hc] at h
  | ok b =>
    obtain ⟨hm, he, _⟩ := checked_live hc
    have dead := retire_dead s b (v.1 b hm).2
    rw [he] at dead
    simp only [resize, hc, replace, Option.elim_some] at h ⊢
    by_cases hn : n = 0
    · simp [hn] at h
    by_cases room : (s.retire b).table.room a n
    · simp only [hn, room, ↓reduceIte]
      exact (install_safe _ _ _ _ room).2 _ dead
    · simp [hn, room] at h

theorem resize_failure {s : Heap} {x : Ptr} {n : Nat} {a : Layout} (pos : 0 < n)
    (h : (resize s x n a).1 = .ok none) : (resize s x n a).2 = s := by
  have fail (old : Option Block) (hf : (replace s old n a false).1 = .ok none) :
      (replace s old n a false).2 = s := by
    simp only [replace, Nat.ne_of_gt pos, ↓reduceIte] at hf ⊢
    split <;> simp_all
  cases x with
  | none => exact fail none h
  | some r =>
    cases hc : s.check r .release 0 with
    | error e => simp [resize, hc]
    | ok b => simp only [resize, hc] at h ⊢; exact fail _ h

theorem resize_zero (s : Heap) (x : Ptr) (a : Layout) :
    resize s x 0 a = ((release s x).1.map (fun _ => none), (release s x).2) := by
  cases x with
  | none => rfl
  | some r => cases h : s.check r .release 0 <;> simp [resize, release, replace, h, Except.map]

theorem replace_success {s : Heap} {old : Option Block} {n : Nat} {a : Layout} {z : Bool}
    {r : Ref} (h : (replace s old n a z).1 = .ok (some r)) :
    let rest := old.elim s s.retire
    rest.table.room a n ∧ r = (Block.mk a n rest.table.next).ref ∧
      (replace s old n a z).2 = rest.install a n (contents s.bytes old n z) := by
  simp only [replace] at h ⊢
  by_cases hn : n = 0
  · simp [hn] at h
  by_cases hr : (old.elim s s.retire).table.room a n
  · simp only [hn, hr, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
    simp [hn, hr, h]
  · simp [hn, hr] at h

theorem resize_bytes {s : Heap} {r r' : Ref} {n : Nat} {a : Layout} {b : Block}
    (hc : s.check r .release 0 = .ok b)
    (hs : (resize s (some r) n a).1 = .ok (some r')) (i : Nat) (hi : i < a.capacity) :
    (resize s (some r) n a).2.bytes (r'.address + i) =
      if i < min n b.capacity then s.bytes (r.address + i) else none := by
  obtain ⟨_, _, base, _, _, offset⟩ := checked_live hc
  have ho := offset (Or.inr rfl)
  simp only [resize, hc] at hs ⊢
  obtain ⟨_, rfl, he⟩ := replace_success hs
  rw [he]
  simp [Heap.install, overlay, Ref.address, Block.ref, hi, contents, base, ho]

theorem select_allows (p : Policy) (n : Nat) (c : Choice) : p.Allows n (p.select n c) := by
  unfold Policy.select
  split
  · assumption
  split <;> simp_all [Policy.Allows]

theorem allocation_profile {p : Policy} {s : Heap} {old : Option Block} {n : Nat}
    {c : Choice} {z : Bool} {r : Ref}
    (h : (replace s old n (p.select n c).layout z).1 = .ok (some r)) :
    0 < n ∧ n ≤ p.maxRequest ∧ p.alignment ∣ r.address ∧
      n ≤ (p.select n c).layout.capacity := by
  obtain ⟨⟨⟨hb, hn, hs, _⟩, _⟩, rfl, _⟩ := replace_success h
  obtain ⟨hz | ⟨hm, ha⟩, _⟩ := select_allows p n c
  · omega
  · exact ⟨hn, hm, ha, hs⟩

theorem measure_bounds {s : Heap} {r : Ref} {b : Block} {c : Choice}
    (v : s.table.Valid) (hc : s.check r .inspect 0 = .ok b) :
    ∃ w, measure s (some r) c = .ok w ∧ w.toNat ≤ b.capacity ∧
      (c.rule ≠ .weak → b.requested ≤ w.toNat) ∧ (c.rule = .exact → w.toNat = b.capacity) := by
  have fit := (v.1 b (checked_live hc).1).1
  unfold Layout.fits at fit
  refine ⟨BitVec.ofNat 64 (c.rule.report b c.guess), by simp [Silmaril.Machine.MemInterface.V2.Sail.Alloc.measure, hc, Except.map], ?_⟩
  have bound : c.rule.report b c.guess < 2^64 := by
    cases c.rule <;> simp only [SizeRule.report] <;> omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  cases c.rule <;> simp [SizeRule.report, fit.2.2.1]

theorem sqlite_size {s : Heap} {r : Ref} {b : Block} (c : Choice)
    (v : s.table.Valid) (hc : s.check r .inspect 0 = .ok b) :
    ∃ w, run .sqlite s c (.msize (some r)) = (.ok w, s) ∧
      w.toNat = b.capacity ∧ b.requested ≤ w.toNat := by
  let d := Policy.sqlite.select 0 c
  have hr : d.rule.rank ≤ 0 := (select_allows Policy.sqlite 0 c).2
  have he : d.rule = .exact := by cases h : d.rule <;> simp_all [SizeRule.rank]
  obtain ⟨w, hm, _, lo, eq⟩ := measure_bounds (c := d) v hc
  exact ⟨w, congrArg (fun x => (x, s)) hm, eq he, lo (by simp [he])⟩

theorem calloc_zeroed {p : Policy} {s : Heap} {c : Choice} {a : ArraySize} {r : Ref}
    (h : (calloc p s c a).1 = .ok (some r)) (i : Nat) (hi : i < scaled a) :
    (calloc p s c a).2.bytes (r.address + i) = some 0 := by
  unfold calloc at h ⊢
  by_cases overflow : 2^64 ≤ scaled a
  · simp only [overflow, ↓reduceIte] at h; contradiction
  simp only [overflow, ↓reduceIte] at h ⊢
  obtain ⟨hr, rfl, he⟩ := replace_success h
  have hb := Nat.lt_of_lt_of_le hi hr.1.2.2.1
  rw [he]
  simp [Heap.install, overlay, Ref.address, Block.ref, contents, hi, hb]

end Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc
