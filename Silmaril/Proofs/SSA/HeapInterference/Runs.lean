module

public import Silmaril.SSA.HeapInterference.Defs

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem determinate (l : 𝔸) (p : Option ℕ) : (family l p).Determinate := by
  cases p with
  | none => exact ptAnyF_determinate l
  | some n =>
    rintro w h u h' u' x x' j j' rfl rfl
    exact ⟨rfl, (of_join_single j).2.2.2.trans (of_join_single j').2.2.2.symm⟩

theorem take_cell (l : 𝔸) : (opponent 𝔸).move (waiting l) ∅ true (holding l) := by
  exact ⟨step_inhale_pt_iff.mpr ⟨join_comm (join_emp _), rfl⟩,
    join_emp _, Finset.disjoint_empty_left _⟩

theorem interference (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k : Code 𝔸)
    (D : Finset 𝔸) (hh : h ∈ (family l p).sat .unit) (hk : Supports (↑D : Set 𝔸) k) :
    (model 𝔸).Mt.ARuns (opponent 𝔸) D (giveUp l p k) h (waiting l) ∅ ∅ k emp (holding l) := by
  have hs : (model 𝔸).Mt.Step (Tree.op (exhaleA .unit (family l p))) h ∅
      (Tree.ret PUnit.unit) emp :=
    Machine.step_exhale_of Heap.w1 (determinate l p) (join_comm (join_emp h)) hh
  have hb : (model 𝔸).Mt.Step (giveUp l p k) h ∅ k emp :=
    hs.op_bind (sd := D) (fun π hπ _ => hk π hπ) (Finset.disjoint_empty_left _)
  have hm := Machine.ARuns.move (take_cell l) (join_comm (join_emp (Heap.single l (.num 0))))
    (Finset.disjoint_empty_left (D ∪ ∅)) (Finset.disjoint_empty_left _)
    (Machine.ARuns.refl (M := (model 𝔸).Mt) (E := opponent 𝔸) _ k emp (holding l))
  simpa only [Finset.union_empty] using
    Machine.ARuns.step (join_emp h) hb (join_emp _) (Finset.disjoint_empty_left D) hm

theorem inhale_empty (l : 𝔸) (q : Option ℕ) (w : Heap 𝔸) (hl : l ∈ w.dom) :
    (model 𝔸).Mt.step (inhaleA .unit (family l q)) w = some ∅ := by
  rw [Machine.withGhostT_step_inhale]
  congr 1
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro o ⟨_, p, _, hp, hj, _⟩
  have : ∃ v, p = Heap.single l v := by
    cases q with
    | none => exact hp
    | some n => exact ⟨.num n, hp⟩
  obtain ⟨v, rfl⟩ := this
  exact (of_join_single hj).2.1 hl

theorem inhale_blocked (l : 𝔸) (q : Option ℕ) (k : Code 𝔸) (w : Heap 𝔸) (hl : l ∈ w.dom) :
    (model 𝔸).Mt.Blocked (takeBack l q k) w := by
  exact ⟨_, _, _, _, .refl _ _, (Tree.node_eq_bind _ _).symm, inhale_empty l q w hl⟩

theorem inhale_no_step (l : 𝔸) (q : Option ℕ) (k : Code 𝔸) (w : Heap 𝔸) (hl : l ∈ w.dom)
    (B : Finset 𝔸) (c : Code 𝔸) (w' : Heap 𝔸) :
    ¬ (model 𝔸).Mt.Step (takeBack l q k) w B c w' := by
  intro hs
  obtain ⟨_, _, hs⟩ := hs.of_op_bind
  obtain ⟨O, b, hstep, hmem, _⟩ := Machine.step_op_iff.1 hs
  rw [inhale_empty l q w hl] at hstep
  obtain rfl := Option.some.inj hstep
  exact hmem

theorem holding_final (l : 𝔸) (N : Finset 𝔸) (a : Bool) (q : (opponent 𝔸).Q) :
    ¬ (opponent 𝔸).move (holding l) N a q := by
  exact fun m => Machine.not_step_ret _ m.1

theorem return_excludes (l : 𝔸) (h : Heap 𝔸) (hl : l ∈ h.dom) (D : Finset 𝔸) :
    ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) D (Tree.ret PUnit.unit) h (waiting l) (holding l) := by
  intro hc
  obtain ⟨_, _, _, _, r⟩ := Machine.aCovers_iff.1 hc
  obtain ⟨_, j⟩ := r.moves_of_ret.2.2.2.fits ⟨h, join_emp h⟩
  exact (of_join_single j).2.1 hl

theorem store_excludes (l : 𝔸) (n : ℕ) (h : Heap 𝔸) (hl : l ∈ h.dom) (D : Finset 𝔸) :
    ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) D (store l n) h (waiting l) (holding l) := by
  intro hc
  obtain ⟨_, _, _, _, r⟩ := Machine.aCovers_iff.1 hc
  rcases r.of_op_bind rfl with ⟨_, _, _, m⟩ | ⟨_, q, _, w, _, _, h₁, _, _, _, j, s, j', _, t, _⟩
  · obtain ⟨_, jf⟩ := m.fits ⟨_, join_emp h⟩
    exact (of_join_single jf).2.1 hl
  · have h₁l : l ∈ h₁.dom := by
      have he := (step_write_iff.mp s).2.2
      have hw : l ∈ w.dom := by rw [he]; exact Finset.mem_insert_self l _
      rw [Heap.join_dom j'] at hw
      exact (Finset.mem_union.mp hw).resolve_right (Finset.disjoint_left.mp (Heap.join_iff.mp j).1 hl)
    obtain ⟨_, jf⟩ := t.moves_of_ret.2.2.2.fits ⟨_, j'⟩
    exact (of_join_single jf).2.1 h₁l

end SSA.HeapInterference.Proofs
