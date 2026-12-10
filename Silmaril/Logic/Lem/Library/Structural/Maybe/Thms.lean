module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Defs

/-! # Parsed Maybe operations under the option equivalence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source
open Core Structural.Source

variable {D : TypeModel} (h : (group old).Realizes D)

/-- Erasing a nominal signature retains an empty size vector. Changing
its spelling does not change the represented datatype. -/
def reprAt (ν : Fin 0 → Nat) (δ : TyEnv 1) :
    Option (δ 0).carrier ≃ Val δ ((header old).self ν 0) :=
  (view h δ).symm.trans (Equiv.cast (congrArg (fun s => Val δ ((header old).self s 0))
    (Subsingleton.elim Fin.elim0 ν)))

def rep {k} (δ : TyEnv (k+1)) : Option (δ 0).carrier ≃ Input D δ :=
  reprAt h sizes (params D δ)

theorem test_rep (ν : Fin 0 → Nat) (δ : TyEnv 1) (x : Option (δ 0).carrier) (i : Fin 2) :
    h.test ν δ 0 i (reprAt h ν δ x) = decide ((if x.isSome then 1 else 0 : Fin 2) = i) := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change h.test _ _ _ _ (pack h δ x) = _
  cases x <;> unfold pack <;> erw [h.test_make] <;> rfl

theorem select_rep (ν : Fin 0 → Nat) (δ : TyEnv 1) (x : (δ 0).carrier) :
    h.select ν δ 0 (1 : Fin 2) (reprAt h ν δ (some x)) (0 : Fin 1) = x := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change h.select _ _ _ _ (pack h δ (some x)) _ = _
  unfold pack; erw [h.select_make]

variable {k : Nat} (δ : TyEnv (k+1))

theorem hit_rep (x : Option (δ 0).carrier) (i : Fin 2) :
    hit h δ i (rep h δ x) = decide ((if x.isSome then 1 else 0 : Fin 2) = i) := by
  unfold hit rep
  erw [test_eq, test_rep]
  simp; rfl

theorem payload_rep (x : (δ 0).carrier) : payload h δ (rep h δ (some x)) = x := by
  unfold payload rep
  erw [project_eq, select_rep]

theorem rows_rep {R : Type} (d : R) (f : (δ 0).carrier → R) (x : Option (δ 0).carrier) :
    rows h δ d f (rep h δ x) = x.elim d f := by
  cases x <;> simp [rows, hit_rep, payload_rep]

theorem cases_rep (δ : TyEnv 2) (d : (δ 1).carrier) (f : (δ 0).carrier → (δ 1).carrier)
    (x : Option (δ 0).carrier) :
    (casesRef h).apply δ d f (rep h (k := 1) δ x) = x.elim d f := by
  rw [cases_code]; exact rows_rep ..

theorem from_rep (δ : TyEnv 1) (d : (δ 0).carrier) (x : Option (δ 0).carrier) :
    (fromRef h).apply δ d (rep h (k := 0) δ x) = x.getD d := by
  rw [from_code]; dsimp only; erw [rows_rep]; cases x <;> rfl

theorem just_rep (δ : TyEnv 1) (x : Option (δ 0).carrier) :
    (justRef h).apply δ (rep h (k := 0) δ x) = x.isSome := by
  rw [just_code]; erw [rows_rep]; cases x <;> rfl

theorem nothing_rep (δ : TyEnv 1) (x : Option (δ 0).carrier) :
    (nothingRef h).apply δ (rep h (k := 0) δ x) = x.isNone := by
  rw [nothing_code]; erw [rows_rep]; cases x <;> rfl

/-- Both prover targets inline the eliminator with the identity as the Just arm. -/
theorem from_inline (A : HOL.Pointed) (d : A.carrier) (x : Option A.carrier) :
    (fromRef h).apply (fun _ => A) d (rep h (k := 0) (fun _ => A) x) =
      (casesRef h).apply (fun _ => A) d id (rep h (k := 1) (fun _ => A) x) := by
  exact (from_rep h (fun _ => A) d x).trans
    ((show x.getD d = x.elim d id by cases x <;> rfl).trans (cases_rep h (fun _ => A) d id x).symm)

/-- Comparisons with Nothing need no decision procedure for the payload type. -/
theorem nothing_iff (δ : TyEnv 1) (x : Input D (k := 0) δ) :
    (nothingRef h).apply δ x = true ↔ x = rep h (k := 0) δ none := by
  obtain ⟨x, rfl⟩ := (rep h (k := 0) δ).surjective x
  rw [nothing_rep, (rep h (k := 0) δ).injective.eq_iff]; cases x <;> simp; rfl

theorem just_iff (δ : TyEnv 1) (x : Input D (k := 0) δ) :
    (justRef h).apply δ x = true ↔ x ≠ rep h (k := 0) δ none := by
  obtain ⟨x, rfl⟩ := (rep h (k := 0) δ).surjective x
  rw [just_rep, ne_eq, (rep h (k := 0) δ).injective.eq_iff]; cases x <;> simp; rfl

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source
