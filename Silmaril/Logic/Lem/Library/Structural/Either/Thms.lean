module

public import Silmaril.Logic.Lem.Library.Structural.Either.Defs

/-! # The parsed sum eliminator and tag tests, including higher-order payloads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Either.Source
open Core Structural.Source

variable {D : TypeModel} (h : (group old).Realizes D)

def reprAt (ν : Fin 0 → Nat) (δ : TyEnv 2) :
    (δ 0).carrier ⊕ (δ 1).carrier ≃ Val δ ((header old).self ν 0) :=
  (view h δ).symm.trans (Equiv.cast (congrArg (fun s => Val δ ((header old).self s 0))
    (Subsingleton.elim Fin.elim0 ν)))

def rep {k} (δ : TyEnv (k+2)) : (δ 0).carrier ⊕ (δ 1).carrier ≃ Input D δ :=
  reprAt h sizes (params D δ)

theorem test_rep (ν : Fin 0 → Nat) (δ : TyEnv 2) (x : (δ 0).carrier ⊕ (δ 1).carrier) (i : Fin 2) :
    h.test ν δ 0 i (reprAt h ν δ x) = decide ((if x.isLeft then 0 else 1 : Fin 2) = i) := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change h.test _ _ _ _ (pack h δ x) = _
  cases x <;> unfold pack <;> erw [h.test_make] <;> rfl

theorem select_left (ν : Fin 0 → Nat) (δ : TyEnv 2) (x : (δ 0).carrier) :
    h.select ν δ 0 (0 : Fin 2) (reprAt h ν δ (.inl x)) (0 : Fin 1) = x := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change h.select _ _ _ _ (pack h δ (.inl x)) _ = _
  unfold pack; erw [h.select_make]

theorem select_right (ν : Fin 0 → Nat) (δ : TyEnv 2) (x : (δ 1).carrier) :
    h.select ν δ 0 (1 : Fin 2) (reprAt h ν δ (.inr x)) (0 : Fin 1) = x := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change h.select _ _ _ _ (pack h δ (.inr x)) _ = _
  unfold pack; erw [h.select_make]

variable {k : Nat} (δ : TyEnv (k+2))

theorem hit_rep (x : (δ 0).carrier ⊕ (δ 1).carrier) (i : Fin 2) :
    hit h δ i (rep h δ x) = decide ((if x.isLeft then 0 else 1 : Fin 2) = i) := by
  unfold hit rep
  erw [test_eq, test_rep]
  simp; rfl

theorem left_rep (x : (δ 0).carrier) : left h δ (rep h δ (.inl x)) = x := by
  unfold left rep; erw [project_eq, select_left]

theorem right_rep (x : (δ 1).carrier) : right h δ (rep h δ (.inr x)) = x := by
  unfold right rep; erw [project_eq, select_right]

theorem rows_rep {R : Type} (f : (δ 0).carrier → R) (g : (δ 1).carrier → R)
    (x : (δ 0).carrier ⊕ (δ 1).carrier) :
    rows h δ f g (rep h δ x) = Sum.elim f g x := by
  cases x <;> simp [rows, hit_rep, left_rep, right_rep]

theorem cases_rep (δ : TyEnv 3) (f : (δ 0).carrier → (δ 2).carrier) (g : (δ 1).carrier → (δ 2).carrier)
    (x : (δ 0).carrier ⊕ (δ 1).carrier) :
    (casesRef h).apply δ f g (rep h (k := 1) δ x) = Sum.elim f g x := by
  rw [cases_code]; exact rows_rep ..

theorem isLeft_rep (δ : TyEnv 2) (x : (δ 0).carrier ⊕ (δ 1).carrier) :
    (leftRef h).apply δ (rep h (k := 0) δ x) = x.isLeft := by
  rw [left_code]; erw [rows_rep]; cases x <;> rfl

theorem isRight_rep (δ : TyEnv 2) (x : (δ 0).carrier ⊕ (δ 1).carrier) :
    (rightRef h).apply δ (rep h (k := 0) δ x) = x.isRight := by
  rw [right_code]; dsimp only; erw [hit_rep, hit_rep]; cases x <;> rfl

end Silmaril.Logic.Lem.Library.Structural.Either.Source
