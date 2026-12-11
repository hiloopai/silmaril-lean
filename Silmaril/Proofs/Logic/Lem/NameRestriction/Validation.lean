module

public import Silmaril.Logic.Lem.NameRestriction.Check

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Elaboration

variable {F : Fragment} {n : Nat} {ns : Namespace} {ls : List String} {Γ : Ctx n ls.length}
    {e : Surface.ExprNode} {t : Linked F n ls.length} {xs : List (Site n)}

theorem eventually (h : Sites ns ls Γ e t xs) : ∃ k, ∀ fuel ≥ k, collect ns fuel ls Γ e t = some ⟨xs,h⟩ := by
  induction h with
  | var a b =>
    refine ⟨1, ?_⟩
    rintro (_|k) enough
    · omega
    · simp [collect, a, b]
  | global a =>
    refine ⟨1, ?_⟩
    rintro (_|k) enough
    · omega
    · simp [collect, a]
  | literal | nil | emptyVector =>
    refine ⟨1, ?_⟩
    rintro (_|k) enough
    · omega
    · rfl
  | paren _ ih | block _ ih | typed _ ih | binop _ ih | cons _ ih | access _ ih
  | function _ ih | patterned _ ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, h f (by omega)]; rfl
  | app _ _ ih jh | pair _ _ ih jh | tuple _ _ ih jh | list _ _ ih jh | vector _ _ ih jh =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨l, g⟩ := jh
    refine ⟨max k l + 1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, h f (by omega), g f (by omega)]; rfl
  | endRows eq =>
    refine ⟨1, ?_⟩
    rintro (_|k) enough
    · omega
    · rw [collect]; split
      · simp_all
      · rename_i other
        cases Option.some.inj (eq.symm.trans other); rfl
  | letCases _ ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, dite_eq_right (matrix_not_direct _ _ _ _)]
      dsimp only
      rw [h f (by omega)]; rfl
  | letDirect mode inp feed _ ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, dite_eq_left mode]
      split
      · simp_all
      · rename_i xs eq
        cases Option.some.inj (inp.symm.trans eq)
        split
        · simp_all
        · rename_i u eq
          cases Option.some.inj (feed.symm.trans eq)
          rw [h f (by omega)]; rfl
  | row eq _ _ ih jh =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨l, g⟩ := jh
    refine ⟨max k l + 1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect]
      split
      · simp_all
      · rename_i other
        cases Option.some.inj (eq.symm.trans other)
        rw [h f (by omega), g f (by omega)]; rfl
  | ite _ _ _ ih jh kh =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨l, g⟩ := jh
    obtain ⟨m, u⟩ := kh
    refine ⟨max k (max l m) + 1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, h f (by omega), g f (by omega), u f (by omega)]; rfl
  | lam spell _ ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect]
      split <;> rename_i eq
      · cases Option.some.inj (spell.symm.trans eq)
        rw [h f (by omega)]; rfl
      · simp_all
  | letIn spell ok _ _ ih jh =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨l, g⟩ := jh
    refine ⟨max k l + 1, ?_⟩
    rintro (_|f) enough
    · omega
    · rw [collect, dite_eq_right (variable_not_direct spell ok _)]
      dsimp only
      split <;> rename_i eq
      · cases Option.some.inj (spell.symm.trans eq)
        split
        · rw [h f (by omega), g f (by omega)]; rfl
        · rename_i bad
          exact (bad ok (Subsingleton.elim _ _)).elim
      · simp_all

variable {F : Fragment} {n : Nat} {ns : Namespace} {ls : List String} {Γ : Ctx n ls.length}
    {e : Surface.Expr} {t : Linked F n ls.length} {rs : Table}

theorem valid_iff : (∃ fuel, (validate ns rs fuel ls Γ e t).isOk) ↔ Safe rs ns ls Γ e.val t := by
  constructor
  · rintro ⟨fuel, h⟩
    cases he : validate ns rs fuel ls Γ e t with
    | error => rw [he] at h; cases h
    | ok a => exact a.down
  · rintro ⟨xs, sites, ok⟩
    obtain ⟨k, h⟩ := eventually sites
    refine ⟨k, ?_⟩
    unfold validate
    rw [h k (Nat.le_refl _)]
    simp only [dite_eq_left ok]
    rfl

end Silmaril.Logic.Lem.NameRestriction.Proofs
