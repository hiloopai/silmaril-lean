module

public import Silmaril.Logic.Lem.Library.Lists.Equations.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equations.Proofs
variable {α β : Type} {f : α → β} {tr : List β → List α → List β} {go : List α → Nat → List β}

theorem map_tr_eq (h : MapSteps f tr go) (acc : List β) (xs : List α) :
    tr acc xs = acc.reverse ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp [h.trNil]
  | cons x xs ih => simp [h.trCons, ih, List.append_assoc]

theorem count_map_eq (h : MapSteps f tr go) (xs : List α) (i : Nat) : go xs i = xs.map f := by
  induction xs generalizing i with
  | nil => exact h.nil _
  | cons x xs ih => simp [h.cons, ih, map_tr_eq h]

theorem all_eq (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e && r) true = xs.all p := by
  suffices h : ∀ a, xs.foldl (fun r e => p e && r) a = (xs.all p && a) by simpa using h true
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc, Bool.and_left_comm]

theorem any_eq (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e || r) false = xs.any p := by
  suffices h : ∀ a, xs.foldl (fun r e => p e || r) a = (xs.any p || a) by simpa using h false
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.or_assoc, Bool.or_left_comm]

theorem splitAtAcc_eq {g : List α → Nat → List α → List α × List α} (h : SplitSteps g)
    (a : List α) (n : Nat) (l : List α) : g a n l = (a.reverse ++ l.take n, l.drop n) := by
  induction l generalizing a n with
  | nil => simp [h.nil]
  | cons x xs ih => cases n <;> simp [h.cons, ih, List.append_assoc]

theorem update_eq (g : List α → Nat → α → List α) (nil : ∀ n e, g [] n e = [])
    (cons : ∀ x xs n e, g (x :: xs) n e = if n = 0 then e :: xs else x :: g xs (n - 1) e)
    (xs : List α) (n : Nat) (e : α) : g xs n e = xs.set n e := by
  induction xs generalizing n with
  | nil => simp [nil]
  | cons x xs ih => cases n <;> simp [cons, ih]

theorem list_update_index_iff (xs : List Nat) :
    (∀ i n e : Nat, i < xs.length → n < xs.length →
      (xs.set n e)[i]? = if i = n ∧ n < xs.length then some e else xs[e]?) ↔ xs.length ≤ 1 := by
  constructor
  · intro h
    by_contra! long
    have len : 0 < xs.length := by omega
    have bad := h 0 1 xs.length len long
    simp [len] at bad
  · intro small i n e hi hn
    have : i = n := by omega
    simp [this, hn]

theorem index_eq {μ : Type} (view : μ ≃ Option α) (g : List α → Nat → μ)
    (nil : ∀ n, g [] n = view.symm none)
    (cons : ∀ x xs n, g (x :: xs) n = if n = 0 then view.symm (some x) else g xs (n - 1))
    (xs : List α) (n : Nat) : view (g xs n) = xs[n]? := by
  induction xs generalizing n with
  | nil => simp [nil]
  | cons x xs ih => cases n <;> simp [cons, ih]

theorem find_eq {μ : Type} (view : μ ≃ Option α) (p : α → Bool) (g : List α → μ)
    (nil : g [] = view.symm none)
    (cons : ∀ x xs, g (x :: xs) = if p x then view.symm (some x) else g xs)
    (xs : List α) : view (g xs) = xs.find? p := by
  induction xs with
  | nil => simp [nil]
  | cons x xs ih => cases hx : p x <;> simp [cons, hx, ih]

theorem findIndices_aux (g : Nat → List α → List Nat) (p : α → Bool) (nil : ∀ i, g i [] = [])
    (cons : ∀ i x xs, g i (x :: xs) = if p x then i :: g (i + 1) xs else g (i + 1) xs)
    (i : Nat) (xs : List α) : g i xs = (indices p xs).map (i + ·) := by
  induction xs generalizing i with
  | nil => simp [nil, indices]
  | cons x xs ih =>
    cases hx : p x <;> simp [cons, indices, hx, ih, List.map_map, Function.comp_def,
      Nat.add_left_comm, Nat.add_comm]

theorem unzip_eq (g : List (α × β) → List α × List β) (nil : g [] = ([], []))
    (cons : ∀ x y xs, g ((x, y) :: xs) = (x :: (g xs).1, y :: (g xs).2))
    (l : List (α × β)) : g l = (l.map Prod.fst, l.map Prod.snd) := by
  induction l with
  | nil => exact nil
  | cons xy xs ih => rcases xy with ⟨x, y⟩; simp [cons, ih]

theorem mem_indices (p : α → Bool) (xs : List α) (i : Nat) :
    i ∈ indices p xs ↔ ∃ x, xs[i]? = some x ∧ p x = true := by
  induction xs generalizing i with
  | nil => simp [indices]
  | cons x xs ih =>
    cases hx : p x <;> cases i <;> simp [indices, hx, ih]

theorem first_index (p : α → Bool) (xs : List α) :
    (indices p xs).head? = xs.findIdx? p := by
  induction xs with
  | nil => simp [indices]
  | cons x xs ih =>
    cases hx : p x <;> simp [indices, hx, ih, List.findIdx?_cons]

end Silmaril.Logic.Lem.Library.Lists.Equations.Proofs
