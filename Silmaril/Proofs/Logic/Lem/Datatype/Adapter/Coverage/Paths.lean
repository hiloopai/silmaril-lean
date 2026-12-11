module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Read

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
open Core
open Pattern (Bits Path Observations Cube)
variable {D : TypeModel} {k : Nat}

private theorem less {j} {α : Type} {x y : α → Bits} (le : j ≤ k) (h : Same k x y) :
    Same j x y := fun v p hp => h v p (hp.trans le)

theorem slots_agree {x y : Nat → Bits}
    (h : ∀ j p, p.length ≤ k → x j p = y j p) (j : Nat) (p : Path) (hp : p.length ≤ k) :
    slots x j p = slots y j p := by
  induction p generalizing j with
  | nil => rfl
  | cons a p ih =>
    have rest : p.length ≤ k := by simp at hp; omega
    cases a
    · exact h j p rest
    · exact ih _ rest

private theorem step_agree (T : Table D) {O Q : @Observations D} (h : Agree k O Q) :
    Agree (k+1) (step T O) (step T Q) := by
  intro c ν δ xs ys args x p hp
  unfold step
  cases e : T c with
  | none =>
    simp only [e]
    cases T.indexed c with
    | none => rfl
    | some r => exact r.bounded _ ν δ xs ys args x _ hp
  | some loc =>
    rcases loc with ⟨⟨H,G⟩, law, i, rfl⟩
    simp only [e]
    have inputs := fun j => less (Nat.le_succ k) (args j)
    match p with
    | [] | false :: _ => rfl
    | true :: path =>
      apply slots_agree (k := k) _ 0 path (by simpa using hp)
      intro j q hq
      cases j with
      | zero => exact agree_read O h δ xs ys inputs _ _ q hq
      | succ j =>
        simp only [contents]
        split
        · exact agree_read O h δ xs ys inputs _ _ q hq
        · rfl

private theorem start (T : Table D) (O Q : @Observations D) : Agree 0 (step T O) (step T Q) := by
  intro c ν δ xs ys args x p hp
  have : p = [] := by simpa using hp
  subst p
  unfold step
  cases e : T c with
  | none =>
    simp only [e]
    cases T.indexed c with
    | none => rfl
    | some r => exact r.bounded _ ν δ xs ys args x _ hp
  | some loc =>
    rcases loc with ⟨⟨H,G⟩, law, i, rfl⟩
    simp only [e]; rfl

private theorem stable (T : Table D) (a b : Nat) (ha : k < a) (hb : k < b) :
    Agree k (iterations T a) (iterations T b) := by
  induction k generalizing a b with
  | zero =>
    cases a <;> cases b <;> first | omega | exact start T _ _
  | succ k ih =>
    cases a <;> cases b <;> first | omega | exact step_agree T (ih _ _ (by omega) (by omega))

private theorem bounded (T : Table D) : Agree k (observations T) (iterations T (k+1)) := by
  intro c ν δ xs ys args x p hp
  exact stable T _ _ (Nat.lt_succ_self p.length) (Nat.lt_succ_of_le hp)
    c ν δ xs ys (fun j => less hp (args j)) x p (le_refl _)

theorem unfolding (T : Table D) : (observations T).named = (step T (observations T)).named := by
  funext c ν δ κ x p
  have same (j : Fin c.arity) : Same (p.length+1) (κ j) (κ j) := fun _ _ _ => rfl
  exact (bounded T c ν δ κ κ same x p (Nat.le_succ _)).trans
    (step_agree T (bounded T) c ν δ κ κ same x p (Nat.le_succ _)).symm

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
