module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Defs

public section
namespace Silmaril.Logic.Isabelle.HOL.Native.Optional.Proofs

open HOLLight

universe u

variable (A B : Carrier.{u})

theorem rep_iff (o : Option A.val) (x : A) : Carrier.Truth (rep A o x) ↔ o = some x := by
  cases o <;> simp [rep, eq_comm]

theorem rep_injective : Function.Injective (rep A) := by
  intro o u he
  have eq (x : A) : o = some x ↔ u = some x := by rw [← rep_iff, ← rep_iff, he]
  cases o with
  | some x => exact ((eq x).mp rfl).symm
  | none => cases u with
    | none => rfl
    | some y => exact (eq y).mpr rfl

theorem cases_rep (d : B) (f : A → B) (o : Option A.val) :
    cases A B d f (rep A o) = o.elim d f := by
  cases o with
  | none =>
    have h : ¬ Carrier.Truth (Carrier.ex A (rep A none)) := by simp [rep_iff]
    exact ite_eq_right h
  | some x =>
    have h := (rep_iff A (some x) x).mpr rfl
    have e := Carrier.choose_spec (rep A (some x)) h
    exact (ite_eq_left ((Carrier.truth_ex _ _).mpr ⟨x, h⟩)).trans
      (congrArg f (Option.some.inj ((rep_iff A (some x) _).mp e).symm))

theorem unique_iff (p : A → Carrier.bool.{u}) (x : A) :
    Carrier.Truth (unique A p x) ↔ Carrier.Truth (p x) ∧ ∀ y, Carrier.Truth (p y) → x = y := by
  simp only [unique, Carrier.truth_conj, Carrier.truth_all, Carrier.truth_imp, Carrier.truth_eq]

open Classical in
theorem theOpt_rep (descr : (A → Carrier.bool.{u}) → A)
    (law : ∀ x, descr (fun y => Carrier.eq A y x) = x) (p : A → Carrier.bool.{u}) :
    unique A p = rep A (if ∃! x, Carrier.Truth (p x) then some (descr p) else none) := by
  funext x
  apply Carrier.bool_ext
  rw [unique_iff, rep_iff]
  split
  · rename_i h
    obtain ⟨a, ha, uniq⟩ := h
    have he (z : A) : Carrier.Truth (p z) ↔ z = a := ⟨uniq z, fun h => h.symm ▸ ha⟩
    rw [description_unique A descr law p a he, Option.some.injEq]
    exact ⟨fun h => (uniq x h.1).symm, fun h => h ▸ ⟨ha, fun y hy => (uniq y hy).symm⟩⟩
  · rename_i h
    exact iff_of_false (fun k => h ⟨x, k.1, fun y hy => (k.2 y hy).symm⟩) (by simp)

end Silmaril.Logic.Isabelle.HOL.Native.Optional.Proofs
