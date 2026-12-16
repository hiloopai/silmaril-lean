module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Cancel
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Cells
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Exchange

/-! # The standard primitives in the extended test -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] {s : State 𝔸}
  (a : 𝔸) (v y : Val 𝔸)

abbrev wr (a : 𝔸) (v : Val 𝔸) : Step 𝔸 Unit := act .write (a, v)
abbrev fr (a : 𝔸) : Step 𝔸 Unit := act .free a
abbrev al (v : Val 𝔸) : Step 𝔸 𝔸 := act .alloc v

theorem free_eq : fr a = giveOut (ptAnyF a) := by
  ext B w x h
  change (HeapTest.fr a B w.heap x h.heap ∧ _) ↔ (HeapTest.giveOut _ _ _ _ _ ∧ _)
  rw [HeapTest.free_eq]
  apply and_congr_right
  rintro ⟨_, _, ⟨_, rfl⟩, j⟩
  dsimp
  rw [added j, Heap.single_dom]
  rfl

theorem read_eq : act (𝔸 := 𝔸) .read a = see (ptValF a) := by
  unfold act see stay
  rw [HeapTest.read_eq]
  rfl

omit [Infinite 𝔸] in
private theorem tape_exists (p : Tape 𝔸 → Prop) : (∃ t, p t) ↔ ∃ h m, p ⟨h, m⟩ :=
  ⟨fun ⟨_, i⟩ => ⟨_, _, i⟩, fun ⟨_, _, i⟩ => ⟨_, i⟩⟩

theorem writes : chain (wr a v) (fun _ => wr a y) = wr a y := by
  ext B w x h
  simp [chain, wr, act, liftStep, change, HeapTest.act, tape_exists, set_set, and_assoc]

theorem eraseWrite : chain (wr a v) (fun _ => fr a) = fr a := by
  ext B w x h
  simp [chain, wr, fr, act, liftStep, change, HeapTest.act, tape_exists, erase_set_eq, and_assoc]

theorem setAlloc : two (al v) (fun a => wr a y) (fun a _ => a) = al y := by
  ext B w x h
  simp [two, chain, tagged, wr, al, act, liftStep, change, HeapTest.act, tape_exists, set_set, and_assoc]

theorem eraseAlloc (k : Cmd 𝔸 X) (h : s.1.Knows s.2.heap) :
    seq (run false (al v)) (fun t => seq (run false (fr t)) (fun _ => k)) s = wait k s := by
  rw [← seq_assoc, chain_run]
  apply replace
  intro E i _ g
  constructor
  · rintro ⟨_, u, _, _, x, _, _, rfl, ⟨⟨rfl, a⟩, j⟩, ⟨rfl, _, b⟩, l⟩
    have t := (u (Finset.mem_union_left _ (Finset.mem_singleton_self x))).2
    refine ⟨_, World.empty, rfl, rfl, tape_eq ?_ ?_⟩
    · rw [b, a, Heap.erase_set (fun p => t (known_dom h p))]
    · simp only [change] at j l
      rw [l, j, Record.pop_push]
  · rintro ⟨_, _, _, _, rfl⟩
    obtain ⟨x, t⟩ := i.2.nonempty
    let w : Tape 𝔸 := ⟨s.2.heap.set x v, s.2.log.push {x} none⟩
    refine ⟨{x}, by simpa [World.Binds], {x}, ∅, x, w, by simp, by simp, ⟨⟨rfl, rfl⟩, rfl⟩,
      ⟨rfl, by simp [w], ?_⟩, (Record.pop_push ..).symm⟩
    exact (Heap.erase_set (fun p => t.2 (known_dom h p)) v).symm

theorem named_thin : ¬ Barrier (ptAnyF a) := by
  apply thin
  rintro _ _ ⟨_, rfl⟩
  simp

theorem fixed_add (m : Record 𝔸) (w : Heap 𝔸) :
    m.add {a} w (Barrier (ptF a v)) (Flexible (ptF a v)) = m.push {a} none := by
  have t : ¬ Barrier (ptF a v) := thin (by rintro _ _ rfl; simp)
  have u : ¬ Flexible (ptF a v) := by
    rintro ⟨_, k⟩
    exact k (fun _ h _ j => h.trans j.symm)
  simp only [Record.add, Record.quiet _ _ t, ite_eq_right u]

theorem makeAlloc (k : 𝔸 → Cmd 𝔸 X) (h : s.1.Knows s.2.heap) :
    seq (run false fresh) (fun x => seq (run false (takeIn (ptF x v))) (fun _ => k x)) s =
      seq (run false (al v)) k s := by
  rw [combine fresh (fun x => takeIn (ptF x v)) (fun x _ => x) k]
  apply replace
  intro E i x g
  constructor
  · rintro ⟨_, n, _, _, _, _, _, rfl, ⟨rfl, rfl⟩, _, ⟨⟨_, rfl, j, _⟩, u⟩, rfl⟩
    refine ⟨_, fun _ p => n (Finset.mem_union_left _ p), ⟨rfl, (of_join_single (join_comm j)).2.2.1⟩, ?_⟩
    dsimp at u
    rwa [added j, Heap.single_dom, fixed_add] at u
  · rintro ⟨_, n, ⟨rfl, r⟩, y⟩
    have f := (n (Finset.mem_singleton_self x)).2
    obtain ⟨D, b, c, d, _⟩ := i.split n World.empty (by simp)
    have e := Heap.join_single (fun p => f (known_dom h p)) v
    obtain ⟨B, _, _, m, _, rfl, _, t⟩ := supply (P := ptF x v) c (h.up b) ⟨(), _, rfl, _, e⟩
    rw [← r] at e
    refine ⟨_, ?_, {x}, B, x, _, ?_, rfl, ⟨rfl, rfl⟩, (), ⟨⟨_, rfl, join_comm e, t⟩, ?_⟩, rfl⟩
    · intro z p
      rcases Finset.mem_union.mp p with p|p
      · exact n p
      · exact ⟨(m p).1, fun q => (m p).2 (b.1 q)⟩
    · exact Finset.disjoint_left.mpr (fun _ p q => (m q).2 (d p).1)
    · dsimp
      rw [added (join_comm e), Heap.single_dom, fixed_add]
      exact y

theorem freeHavoc (k : Cmd 𝔸 X) (h : s.1.Knows s.2.heap) (e : wait k = k) :
    havoc (ptAnyF a) (seq (run false (fr a)) (fun _ => k)) s = seq (run false (fr a)) (fun _ => k) s := by
  rw [free_eq, havoc]
  apply Ans.congrBind
  rintro _ ⟨_, E, w⟩ ⟨_, i, _, _, ⟨_, v, m, n⟩, _⟩
  have t := erase (s := (E, w)) (R := fun _ => ptAnyF a) (named_thin a) k
    (((known_join n).mp h).2.up i) ⟨(), v, m, _, join_comm n⟩ (fun _ => Set.Subset.rfl) (fun _ => ptAnyF_determinate a)
  rwa [e] at t

end SSA.HeapTest.Refill
