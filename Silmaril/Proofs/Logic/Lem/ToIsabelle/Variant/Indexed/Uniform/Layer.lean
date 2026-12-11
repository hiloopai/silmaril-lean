module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Defs

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Proofs
open Core Datatype Datatype.Indexed Example.Vine

variable {D : TypeModel} {H : Header} {G : Group H}
  {h : Adapter.Interpretation G D} {i : H.Index} {q : Instance (h.head i)}
  {A B : Type} (a : Unary h i q A) (b : Unary h i q B)

theorem unary_match (x : Carrier D (h.head i) q) (v : A) :
    x = a.make v ↔ a.hit x = true ∧ a.get x = v := by
  unfold Unary.make Unary.hit Unary.get
  rw [h.match_iff]
  apply and_congr_right
  intro _
  constructor
  · intro eq; rw [eq, at_one]; simp
  · intro eq; funext j
    have hj : j = z a.arity := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt a.arity))
    subst j; rw [at_one, ← eq]; simp

theorem bijective (different : a.tag ≠ b.tag) (both : ∀ c, c = a.tag ∨ c = b.tag) :
    Function.Bijective (Sum.elim a.make b.make) := by
  have ha := fun v => (unary_match a _ v).mp rfl
  have hb := fun v => (unary_match b _ v).mp rfl
  have ne (u : A) (v : B) : a.make u ≠ b.make v := by
    intro eq
    have t := (ha u).1
    rw [eq] at t
    exact different ((of_decide_eq_true t).symm.trans (of_decide_eq_true (hb v).1))
  constructor
  · rintro (u | u) (v | v) eq
    · exact congrArg Sum.inl ((ha u).2.symm.trans ((congrArg a.get eq).trans (ha v).2))
    · exact (ne u v eq).elim
    · exact (ne v u eq.symm).elim
    · exact congrArg Sum.inr ((hb u).2.symm.trans ((congrArg b.get eq).trans (hb v).2))
  · intro x
    rcases both (h.tag i q.1 q.2 x) with l | r
    · exact ⟨.inl _, ((unary_match a _ _).mpr ⟨decide_eq_true l, rfl⟩).symm⟩
    · exact ⟨.inr _, ((unary_match b _ _).mpr ⟨decide_eq_true r, rfl⟩).symm⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Proofs
