module

public import Silmaril.SSA.HeapOwnership.Defs

/-! New proofs of the A5 write test in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapOwnership.Proofs

open Nom SepAlg SSA.Std Machine NonblockingPaths.Op

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {v w : Val A} {h : Heap A}

omit [Infinite A] in
private theorem fits_single (hl : l ∉ h.dom) (w : Val A) :
    (stationary A (Heap.single l w)).Fits h .unit :=
  ⟨_, Heap.join_iff.mpr ⟨by simpa [stationary] using hl, rfl⟩⟩

theorem write_exit (hl : l ∉ h.dom) (hne : v ≠ w) (D : Finset A) :
    let E := stationary A (Heap.single l w)
    (model A).Mt.AExitsTo E D (writeT l w) h .unit ∅ .unit (Res.mk ∅ (PUnit.unit, h)) ∧
      ∀ N o, ¬ (model A).Mt.AExitsTo E D (writes l v w) h .unit N .unit o := by
  intro E
  obtain ⟨t, j⟩ := fits_single hl w
  constructor
  · have e := (of_join_single j).1
    have s : (model A).Mt.Step (writeT l w) t ∅ (Tree.ret PUnit.unit) t :=
      step_write_iff.mpr ⟨by simp [t.hdom, e], rfl, (set_eq_self e).symm⟩
    have ex : (model A).Mt.AExits E D (writeT l w) h .unit (∅ ∪ ∅) ∅ PUnit.unit h .unit :=
      .step j s j (Finset.disjoint_empty_left _) (.ret _ _ _ _)
    exact ⟨∅, PUnit.unit, h, by simpa using ex, rfl⟩
  · rintro N o ⟨_, _, _, ex, _⟩
    obtain ⟨_, _, t₀, t₁, _, _, h₁, _, _, _, j₀, st, j₁, _⟩ :=
      ex.of_op_bind (a := writeA l v) (k := fun _ => writeT l w) rfl
    have keep := (write_stay hl j₀ st j₁).2
    subst h₁
    have same := join_func j₁ j₀
    have put := (step_write_iff.mp st).2.2
    have val := (of_join_single j₀).1
    rw [← same, put, Heap.set_val, ite_eq_left rfl] at val
    exact hne (Option.some.inj val)

theorem write_not_refNom (hl : l ∉ h.dom) (hne : v ≠ w) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (writeT l w) (writes l v w) h := by
  intro ref
  let D := n ∪ supp (Heap.single l w)
  obtain ⟨ex, no⟩ := write_exit hl hne D
  exact no _ _ (ref.exits (stationary A (Heap.single l w)) D .unit Finset.subset_union_left
    (stationary_named Finset.subset_union_right) (fun _ _ => rfl) (fits_single hl w) _ _ _ ex)

theorem write_agreeNom_iff (hne : v ≠ w) {n : Finset A} (hh : supp h ⊆ n) (hw : supp w ⊆ n) :
    (model A).Mt.AgreeNom n (writes l v w) (writeT l w) h ↔ l ∈ h.dom := by
  constructor
  · intro ag
    by_contra hl
    exact write_not_refNom hl hne n (agreeNom_iff.mp ag).2
  · exact fun hl => agreeNom_write_write hl hh hw

end SSA.HeapOwnership.Proofs
