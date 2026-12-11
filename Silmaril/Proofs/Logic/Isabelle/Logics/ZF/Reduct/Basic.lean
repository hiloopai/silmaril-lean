module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Reduct

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF
open Silmaril.Logic.SetTheory Function

variable {M : Type*} [Membership M M] (A : Algebra M)

private noncomputable def pair (x y : M) :=
  FOL.eval (model A) ![x, y] (upair (.var 0) (.var 1))

private theorem mem_pair (x y w : M) : w ∈ pair A x y ↔ w = x ∨ w = y :=
  mem_upair A ![x, y] (.var 0) (.var 1) w

include A in
theorem irrefl (x : M) : x ∉ x := by
  have hx := (mem_pair A x x x).2 (Or.inl rfl)
  rcases A.regular (pair A x x) with h | ⟨z, hz, hz'⟩
  · exact (A.not_mem_empty x (h ▸ hx)).elim
  · have e := ((mem_pair A x x z).1 hz).elim id id
    subst z
    exact fun h => hz' x h hx

private noncomputable def next (x : M) : M :=
  FOL.eval (model A) ![x] (succ (.var 0))

private theorem mem_next (x w : M) : w ∈ next A x ↔ w ∈ x ∨ w = x :=
  mem_succ A ![x] (.var 0) w

private theorem next_mem {x : M} (hx : x ∈ A.infinite) : next A x ∈ A.infinite := by
  obtain ⟨z, hz, he⟩ := A.inductiveSet x hx
  rw [A.ext _ z fun w => (mem_next A x w).trans (he w).symm]
  exact hz

private noncomputable def tower (a : M) : ℕ → M
  | 0 => a
  | n + 1 => next A (tower a n)

private theorem tower_mem (n : ℕ) : tower A A.empty n ∈ A.infinite := by
  induction n with
  | zero => exact A.empty_mem
  | succ _ ih => exact next_mem A ih

private theorem tower_lt (a : M) {n m : ℕ} (h : n < m) : tower A a n ∈ tower A a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    apply (mem_next A _ _).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr rfl

private theorem tower_injective (a : M) : Injective (tower A a) := by
  intro n m h
  rcases lt_trichotomy n m with hn | he | hm
  · exact (irrefl A _ (h ▸ tower_lt A a hn)).elim
  · exact he
  · exact (irrefl A _ (h ▸ tower_lt A a hm)).elim

include A in
/-- The stronger semantic replacement scheme collects the successive
von Neumann successors of any given set, indexed inside the inductive set. -/
theorem exists_inf (a : M) :
    ∃ b : M, a ∈ b ∧ ∀ z ∈ b, ∃ w : M, z ∈ w ∧ w ∈ b := by
  let P := fun i z => ∃ n : ℕ, i = tower A A.empty n ∧ z = tower A a n
  have hf : ∀ i ∈ A.infinite, ∀ z w, P i z → P i w → z = w := by
    rintro i _ z w ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
    rw [tower_injective A A.empty (hn.symm.trans hm)]
  have hi := A.mem_image A.infinite P hf
  have hn (n : ℕ) : tower A a n ∈ A.image A.infinite P :=
    (hi _).2 ⟨_, tower_mem A n, n, rfl, rfl⟩
  refine ⟨_, hn 0, fun z hz => ?_⟩
  obtain ⟨_, _, n, _, rfl⟩ := (hi z).1 hz
  exact ⟨_, tower_lt A a (Nat.lt_succ_self n), hn (n + 1)⟩

include A in
private theorem rep (P : M → M → Prop) (a : M) (h : ∀ x, ∃ y, ∀ z, P x z → z = y) :
    ∃ b : M, ∀ y, y ∈ b ↔ ∃ x ∈ a, P x y := by
  refine ⟨A.image a P, A.mem_image a P ?_⟩
  intro x _ y z hy hz
  obtain ⟨_, he⟩ := h x
  exact (he _ hy).trans (he _ hz).symm

include A in
private theorem sep (P : M → Prop) (a : M) : ∃ b : M, ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  obtain ⟨b, hb⟩ := rep A (fun x y => y = x ∧ P x) a (fun x => ⟨x, fun _ h => h.1⟩)
  exact ⟨b, fun x => by simpa using hb x⟩

include A in
theorem toSetTheory (V : Type*) [DecidableEq V] : Silmaril.Logic.SetTheory.ZF M V := by
  constructor
  · intro x y z h ρ
    simp at h
    simp [Axioms.ext, Wff.imp, Wff.all, Wff.iff, Wff.mem, Wff.eq, h]
    exact A.ext _ _
  · intro x y z w φ h ρ
    simp at h
    obtain ⟨⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw⟩ := h
    simp only [Axioms.rep, Wff.imp, Wff.all, Wff.ex, Wff.iff, Wff.and, Wff.mem, Wff.eq,
      update_apply, hxy, hxz, hxw, hyz, hyw, hzw, (Ne.symm hyz), (Ne.symm hzw), (Ne.symm hyw), ite_false,
      ite_true, update_comm hyz, update_comm hyw, update_comm hzw, update_idem]
    exact rep A _ (ρ x)
  · intro x y z φ h hy _ ρ
    simp at h
    obtain ⟨⟨hxy, hxz⟩, hyz⟩ := h
    simp only [Axioms.sep, Wff.and, Wff.iff, Wff.mem, Wff.all, Wff.ex, update_apply, hxy, (Ne.symm hxy),
      (Ne.symm hxz), (Ne.symm hyz), ite_false, ite_true, update_comm (Ne.symm hxy), hy.apply]
    exact sep A _ (ρ z)
  · intro x y ρ
    by_cases e : x = y
    · subst y
      simp only [Axioms.nul, Wff.not, Wff.mem, Wff.all, Wff.ex, update_self]
      exact ⟨A.empty, irrefl A⟩
    · simp [Axioms.nul, Wff.not, Wff.mem, Wff.all, Wff.ex, e]
      exact ⟨A.empty, A.not_mem_empty⟩
  · intro x y z w h ρ
    simp at h
    simp [Axioms.pow, Wff.imp, Wff.mem, Wff.all, Wff.ex, h]
    exact ⟨A.power _, fun z hz => (A.mem_power z _).2 hz⟩
  · intro x y z w h h' ρ
    simp at h h'
    simp only [Axioms.pr, Wff.imp, Wff.or, Wff.eq, Wff.mem, Wff.all, Wff.ex, update_apply, h, h',
      ite_false, ite_true]
    exact ⟨pair A _ _, fun w hw => (mem_pair A _ _ w).2 hw⟩
  · intro x y z w h ρ
    simp at h
    simp only [Axioms.un, Wff.imp, Wff.and, Wff.mem, Wff.all, Wff.ex, update_apply, h,
      ite_false, ite_true]
    exact ⟨A.bigUnion _, fun z ⟨w, hz, hw⟩ => (A.mem_union z _).2 ⟨w, hw, hz⟩⟩
  · intro x y z h ρ
    simp only [Axioms.reg, Wff.imp, Wff.not, Wff.and, Wff.mem, Wff.all, Wff.ex, update_apply]
    simp at h
    simp only [h, ite_false, ite_true]
    rintro ⟨a, ha⟩
    exact (A.regular (ρ x)).resolve_left fun e => A.not_mem_empty a (e ▸ ha)
  · intro x y z w h ρ
    simp at h
    simp [Axioms.inf, Wff.imp, Wff.and, Wff.mem, Wff.all, Wff.ex, h]
    exact exists_inf A (ρ x)
  · intro x y z w h ρ
    simp at h
    simp [Axioms.inf2, Wff.imp, Wff.iff, Wff.or, Wff.eq, Wff.not, Wff.and, Wff.mem,
      Wff.all, Wff.ex, h]
    exact ⟨A.infinite, ⟨A.empty, A.empty_mem, A.not_mem_empty⟩, A.inductiveSet⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Reduct
