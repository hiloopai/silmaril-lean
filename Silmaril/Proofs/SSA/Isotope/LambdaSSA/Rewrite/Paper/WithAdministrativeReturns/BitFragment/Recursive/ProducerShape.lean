module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.BitFragment.Recursive.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.BitFragment.Recursive
  (Code Normal push)

/-- Requests in producer position need a term-case split to normalize in general. -/
@[expose] def RequestFree : {k n : Nat} → Code k n → Prop
  | _, _, .ret .. => True
  | _, _, .letUnit b => RequestFree b
  | _, _, .letBit a b => RequestFree a ∧ RequestFree b
  | _, _, .ask .. => False

/-- The parameter allows an explicit case-split rule in the general replay. -/
@[expose] def Producers (split : Prop) : {k n : Nat} → Code k n → Prop
  | _, _, .ret .. => True
  | _, _, .letUnit b => Producers split b
  | _, _, .letBit a b => (RequestFree a ∨ split) ∧ Producers split a ∧ Producers split b
  | _, _, .ask _ _ l r => Producers split l ∧ Producers split r

theorem producers_true {k n : Nat} (c : Code k n) : Producers True c := by
  induction c with
  | ret => trivial
  | letUnit _ ih => exact ih
  | letBit _ _ ia ib => exact ⟨.inr trivial, ia, ib⟩
  | ask _ _ _ _ il ir => exact ⟨il, ir⟩

/-- The ordered leaf labels do not depend on the capture map. -/
private def exits : {k n : Nat} → Code k n → List (Fin k)
  | _, _, .ret out _ => [out]
  | _, _, .letUnit b => exits b
  | _, _, .letBit a b => (exits a).flatMap fun _ => exits b
  | _, _, .ask _ _ l r => exits l ++ exits r

private theorem bind_exitOrder {k n : Nat} (a : Normal 1 n)
    (next : ∀ m, (Fin n → Fin m) → Fin m → Normal k m) (order : List (Fin k))
    (same : ∀ m captures payload, (next m captures payload).exitOrder = order) :
    (a.bind next).exitOrder = a.exitOrder.flatMap (fun _ => order) := by
  induction a with
  | ret => simpa [Normal.bind, Normal.exitOrder] using same _ id _
  | ask _ _ _ _ il ir =>
    simp only [Normal.bind, Normal.exitOrder, List.flatMap_append]
    rw [il _ (fun m captures payload => same m (captures ∘ Fin.succ) payload),
      ir _ (fun m captures payload => same m (captures ∘ Fin.succ) payload)]

private theorem normalize_exitOrder {k n : Nat} (c : Code k n) {m : Nat} (ρ : Fin n → Fin m) :
    (c.normalize ρ).exitOrder = exits c := by
  induction c generalizing m with
  | ret => rfl
  | letUnit _ ih => exact ih ρ
  | letBit a b ia ib =>
    unfold Code.normalize exits
    rw [bind_exitOrder _ _ (exits b) (fun _ _ _ => ib _), ia]
  | ask _ _ _ _ il ir => simp only [Code.normalize, Normal.exitOrder, exits, il, ir]

private theorem length_const_flatMap {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap fun _ => ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem exits_pos {k n : Nat} (c : Code k n) : 0 < (exits c).length := by
  induction c with
  | ret => simp [exits]
  | letUnit _ ih => exact ih
  | letBit _ _ ia ib => simpa only [exits, length_const_flatMap] using Nat.mul_pos ia ib
  | ask _ _ _ _ il ir => simp only [exits, List.length_append]; omega

private theorem requestFree_of_length {k n : Nat} (c : Code k n)
    (one : (exits c).length = 1) : RequestFree c := by
  induction c with
  | ret => trivial
  | letUnit _ ih => exact ih one
  | letBit a b ia ib =>
    simp only [exits, length_const_flatMap] at one
    exact ⟨ia (Nat.eq_one_of_mul_eq_one_right one), ib (Nat.eq_one_of_mul_eq_one_left one)⟩
  | ask _ _ l r _ _ =>
    have hl := exits_pos l
    have hr := exits_pos r
    simp only [exits, List.length_append] at one
    omega

private theorem const_flatMap_nodup {α β : Type} (xs : List α) (ys : List β)
    (h : (xs.flatMap fun _ => ys).Nodup) (pos : 0 < ys.length) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      cases ys with
      | nil => simp at pos
      | cons y ys =>
        simp only [List.flatMap_cons, List.cons_append, List.nodup_cons] at h
        exact (h.1 (by simp)).elim

private theorem requestFree_producers {k n : Nat} (c : Code k n)
    (h : RequestFree c) : Producers False c := by
  induction c with
  | ret => trivial
  | letUnit _ ih => exact ih h
  | letBit _ _ ia ib => exact ⟨.inl h.1, ia h.1, ib h.2⟩
  | ask => exact False.elim h

private theorem producers_of_exits_nodup {k n : Nat} (c : Code k n)
    (nd : (exits c).Nodup) : Producers False c := by
  induction c with
  | ret => trivial
  | letUnit _ ih => exact ih nd
  | letBit a b _ ib =>
    have le := const_flatMap_nodup (exits a) (exits b) nd (exits_pos b)
    have pos := exits_pos a
    have one : (exits a).length = 1 := by omega
    have h := requestFree_of_length a one
    have hb : (exits b).Nodup := by
      cases e : exits a with
      | nil => simp [e] at pos
      | cons x xs =>
        simp only [exits, e, List.flatMap_cons] at nd
        exact nd.of_append_left
    exact ⟨.inl h, requestFree_producers a h, ib hb⟩
  | ask _ _ l r il ir =>
    change ((exits l) ++ (exits r)).Nodup at nd
    exact ⟨il nd.of_append_left, ir nd.of_append_right⟩

theorem producers_of_nodup {k n m : Nat} (c : Code k n) (ρ : Fin n → Fin m)
    (nd : (c.normalize ρ).exitOrder.Nodup) : Producers False c :=
  producers_of_exits_nodup c (normalize_exitOrder c ρ ▸ nd)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive
