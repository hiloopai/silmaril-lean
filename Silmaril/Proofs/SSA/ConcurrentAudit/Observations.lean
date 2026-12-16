module

public import Silmaril.SSA.ConcurrentAudit.Observations.Defs

/-! New proofs for the observation tests in Neel Krishnaswami's *ssa-v2*,
concurrent model §5.8. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Observations.Proofs

open Nom Seg

theorem feedback_dead (m : Mark) :
    () ∈ (Obs.dagger (fun _ _ => True) (feedback m) ()).dead ↔ m.moved = false := by
  constructor
  · rintro ⟨_, z, _, h | ⟨I, hz, tail⟩⟩
    · exact h.elim
    obtain ⟨_, k, _, e, no, _⟩ := tail z hz
    exact (Prod.mk.inj e).1 ▸ no
  · intro h
    exact ⟨1, (), .refl _, .inr ⟨fun _ => True, trivial, fun _ _ =>
      ⟨trivial, m, (), rfl, h, trivial⟩⟩⟩

theorem feedback_inf (m : Mark) :
    (Obs.dagger (fun _ _ => True) (feedback m) ()).inf ↔ m.marked = true := by
  constructor
  · rintro (⟨_, _, _, h⟩ | ⟨I, hz, tail⟩)
    · exact h.elim
    obtain ⟨k, _, r, marked, _⟩ := tail () hz
    by_contra! no
    have unmarked {u v k} (p : Obs.Reach (feedback m) k u v) : k.marked = false := by
      induction p with
      | refl => rfl
      | head e _ ih => rw [Mark.marked_mul, (Prod.mk.inj e).1, Bool.eq_false_iff.mpr no, ih]; rfl
    rw [unmarked r] at marked
    cases marked
  · intro h
    exact .inr ⟨fun _ => True, trivial, fun _ _ =>
      ⟨m * 1, (), .head rfl (.refl _), by rw [mul_one]; exact h, trivial⟩⟩

private theorem unitSupp : supp (𝔸 := ℕ) () = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

private theorem private_mem {B : Finset ℕ} {a b : ℕ}
    (eq : Res.mk {a} a = Res.mk B b) : b ∈ B := by
  have h := congrArg (supp (𝔸 := ℕ)) eq
  rw [Res.supp_mk, Res.supp_mk, supp_name, supp_name, Finset.sdiff_self] at h
  exact Finset.sdiff_eq_empty_iff_subset.mp h.symm (Finset.mem_singleton_self _)

theorem hidden_eq {L : Type} (a b : ℕ) : hidden (L := L) a = hidden b := by
  unfold hidden
  congr 1
  refine Res.mk_eq_mk.mpr ⟨FinPerm.swap a b, FinPerm.swap_apply_left a b, ?_⟩
  intro c hc
  rw [supp_name, Finset.mem_singleton] at hc
  subst c
  simp

theorem guess_equivariant (π : FinPerm ℕ) (m : Mark) (o : Res ℕ ℕ) :
    (m, o) ∈ (guess ()).ex → (m, π • o) ∈ (guess ()).ex := by
  rintro ⟨b, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨π • b, by rw [Res.smul_mk, Finset.map_empty]⟩

theorem guess_unbounded (D : Finset ℕ) :
    ∃ o, (1, o) ∈ (guess ()).ex ∧ ¬ supp o ⊆ D := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset D
  refine ⟨Res.mk ∅ b, ⟨b, rfl⟩, fun sub => hb (sub ?_)⟩
  rw [Res.supp_mk, supp_name, Finset.sdiff_empty]
  exact Finset.mem_singleton_self b

theorem guess_not_assoc (a : ℕ) :
    rawBind ∅ (rawBind ∅ (hidden a) forget) guess ≠
      rawBind ∅ (hidden a) (fun b => rawBind ∅ (forget b) guess) := by
  intro eq
  have right : (1, Res.mk {a} a) ∈
      (rawBind ∅ (hidden a) (fun b => rawBind ∅ (forget b) guess)).ex := by
    simp only [rawBind, hidden, forget, Obs.ret_bind]
    refine ⟨{a}, a, by rw [supp_name], Finset.disjoint_empty_right _, rfl, Res.mk ∅ a, ?_,
      by rw [Res.nu_mk, Finset.union_empty]⟩
    exact ⟨∅, (), Finset.empty_subset _, Finset.disjoint_empty_left _, rfl, Res.mk ∅ a,
      ⟨a, rfl⟩, nu_empty _⟩
  rw [← eq] at right
  obtain ⟨_, _, _, _, ⟨B, ⟨⟩, hs, _, _, y, ⟨b, hb⟩, e⟩, _⟩ := right
  have hB := Finset.subset_empty.mp (unitSupp ▸ hs)
  rw [hB, nu_empty, (Prod.mk.inj hb).2] at e
  exact Finset.notMem_empty b (private_mem e.symm)

theorem literal_not_assoc (a : ℕ) :
    rawBind {a} (rawBind ∅ (hidden a) report) (give a) ≠
      rawBind {a} (hidden a) (fun b => rawBind {a} (report b) (give a)) := by
  intro eq
  have left : a ∈ (rawBind {a} (rawBind ∅ (hidden a) report) (give a)).dead := by
    apply Or.inl
    simp only [rawBind, hidden, Obs.ret_bind]
    exact ⟨{a}, a, by rw [supp_name], Finset.disjoint_empty_right _, rfl, rfl⟩
  rw [eq, rawBind, hidden, Obs.ret_bind] at left
  obtain ⟨B, b, _, avoid, same, h | ⟨_, _, _, _, _, _, _, _, bad⟩⟩ := left
  · have ab : a = b := h
    exact Finset.disjoint_left.mp avoid (private_mem same) (by rw [← ab]; exact Finset.mem_singleton_self _)
  · exact bad

end SSA.ConcurrentAudit.Observations.Proofs
