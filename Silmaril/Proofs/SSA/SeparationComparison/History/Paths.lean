module

public import Silmaril.SSA.SeparationComparison.History.Defs
import Silmaril.Proofs.SSA.SeparationComparison.History.Pair

/-! A concrete stale read on Neel Krishnaswami's original release/acquire
machine, with the write already complete. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History.Proofs
open Nom SepAlg Machine RA

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {τ ρ x : A}

private theorem perform {a : (raSig A V).Act} {F : Upd A V ((raSig A V).R a)}
    {b : (raSig A V).R a} {w : WStore A V} {s : Store A V}
    (step : (raMachine A V).step a w.1 = relStep (Out τ x F) w.1)
    (o : Out τ x F w.1 b s) :
    ∃ w' : WStore A V, w'.1 = s ∧ (raW A V).Step (Tree.op a) w ∅ (Tree.ret b) w' := by
  apply Step.sub ra_keeps
  exact step_op_iff.mpr ⟨_, b, step.trans (relStep_some ⟨b, s, o⟩), ⟨b, s, o, rfl⟩,
    Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

private theorem select_read {H : Hist A V} {t : ℕ} {v : V} {U : View A} {w : WStore A V}
    (hr : ρ ≠ x) (hv : w.1.val ρ = some (.view .zero)) (hx : w.1.val x = some (.hist H))
    (msg : H.msg t = some (v, U)) :
    ∃ w', (raW A V).Step (Tree.op ⟨RKind.read, (ρ, x)⟩) w ∅ (Tree.ret v) w' := by
  obtain ⟨w', _, run⟩ := perform (a := ⟨RKind.read, (ρ, x)⟩) (F := readF x) (w := w) rfl
    ⟨hr, _, _, _, _, hv, hx, ⟨.zero, H, t, U, rfl, rfl, Nat.zero_le t, msg, rfl, rfl⟩, rfl⟩
  exact ⟨w', run⟩

theorem after_write (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) :
    let M := raW A (Val A)
    ∃ s, M.Step (Tree.op ⟨RKind.write, (τ, x, .num n)⟩) w ∅ (Tree.ret ()) s ∧
      ∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, M.Step (Tree.op ⟨RKind.read, (ρ, x)⟩) s ∅ (Tree.ret b) t := by
  intro M
  let H : Hist A (Val A) := Hist.empty.add 0 (.num m, View.zero)
  let U := View.zero.set x 1
  let H' := H.add 1 (Val.num n, U)
  change Join (initial τ ρ x m).1 g.1 w.1 at frame
  have hv : w.1.val τ = some (.view .zero) :=
    Store.join_val frame (by simp [initial, Silmaril.SSA.RARawTriples.initial])
  have hr' : w.1.val ρ = some (.view .zero) :=
    Store.join_val frame (by simp [initial, Silmaril.SSA.RARawTriples.initial])
  have hx : w.1.val x = some (.hist H) := Store.join_val frame (by
    simp [initial, Silmaril.SSA.RARawTriples.initial, hr.symm, ht.symm, Heap.single_val, H])
  have o : Out τ x (writeF x (.num n)) w.1 ()
      ((w.1.put x (some (.hist H'))).put τ (some (.view U))) :=
    ⟨ht, _, _, _, _, hv, hx, ⟨.zero, H, 1, rfl, rfl, Nat.zero_lt_one, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨s, ev, st⟩ := perform (a := ⟨RKind.write, (τ, x, .num n)⟩) (w := w) rfl o
  have hu : s.1.val ρ = some (.view .zero) := by
    rw [ev, Store.put_val_ne _ _ hn.symm, Store.put_val_ne _ _ hr, hr']
  have hh : s.1.val x = some (.hist H') := by
    rw [ev, Store.put_val_ne _ _ ht.symm, Store.put_val_self]
  refine ⟨s, st, ?_⟩
  rintro b (rfl | rfl)
  · exact select_read hr hu hh (t := 0) (U := .zero) rfl
  · exact select_read hr hu hh (t := 1) (U := U) rfl

theorem pair_values (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) (b : Val A) :
    (∃ w', (raW A (Val A)).Exits (pair τ ρ x (.num n)) w ∅ ((), b) w') ↔
      b = .num m ∨ b = .num n := by
  refine ⟨fun ⟨_, e⟩ => (pair_bound hn ht hr m n frame).2 _ _ _ _ e, ?_⟩
  intro val
  obtain ⟨s, put, rd⟩ := after_write hn ht hr m n frame
  obtain ⟨t, read⟩ := rd b val
  let a : (raSig A (Val A)).Act := ⟨.write, (τ, x, .num n)⟩
  let c : (raSig A (Val A)).Act := ⟨.read, (ρ, x)⟩
  let D := supp (𝔸 := A) a ∪ supp c ∪ supp w
  have known : Known D (Tree.op a) (Tree.op c) w :=
    ⟨Tree.supports_op ((supp_supports a).mono
        (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left))),
      Tree.supports_op ((supp_supports c).mono
        (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))),
      Finset.subset_union_right⟩
  have pool : (raW A (Val A)).PExits D (Tree.op a) (Tree.op c) w (∅ ∪ (∅ ∪ ∅)) () b t :=
    .step (.left put) (Finset.disjoint_empty_left _)
      (.step (.right read) (Finset.disjoint_empty_left _) (.ret ..))
  rw [Finset.union_empty, Finset.union_empty] at pool
  exact ⟨t, (raWSched.exitsD_of_pExits raW_noInvent pool known).exits⟩

end SSA.SeparationComparison.History.Proofs
