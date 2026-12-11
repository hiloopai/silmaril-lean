module

public import Silmaril.Logic.Lem.Library.Lists.Equations.Defs
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Equations

/-! # Uniqueness and target values of the ordinary list equations -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equations
variable {α β : Type} {f : α → β} {tr : List β → List α → List β} {go : List α → Nat → List β}

theorem null_eq (l : List α) : l.isEmpty = true ↔ l = [] := by simp

theorem length_eq (g : List α → Nat) (nil : g [] = 0)
    (cons : ∀ x xs, g (x :: xs) = g xs + 1) (l : List α) : g l = l.length := by
  induction l <;> simp_all

theorem append_eq (g : List α → List α → List α) (nil : ∀ ys, g [] ys = ys)
    (cons : ∀ x xs ys, g (x :: xs) ys = x :: g xs ys) (l r : List α) : g l r = l ++ r := by
  induction l <;> simp_all

theorem snoc_eq (g : List α → List α → List α) (nil : ∀ ys, g [] ys = ys)
    (cons : ∀ x xs ys, g (x :: xs) ys = x :: g xs ys) (e : α) (xs : List α) :
    g xs [e] = xs ++ [e] :=
  append_eq g nil cons xs [e]

theorem reverseAppend_eq (g : List α → List α → List α) (nil : ∀ ys, g [] ys = ys)
    (cons : ∀ x xs ys, g (x :: xs) ys = g xs (x :: ys)) (l r : List α) :
    g l r = l.reverse ++ r := by
  induction l generalizing r <;> simp_all [List.append_assoc]

theorem reverse_eq (g : List α → List α → List α) (nil : ∀ ys, g [] ys = ys)
    (cons : ∀ x xs ys, g (x :: xs) ys = g xs (x :: ys)) (xs : List α) :
    g xs [] = xs.reverse := by
  rw [reverseAppend_eq g nil cons, List.append_nil]

theorem map_tr_eq (h : MapSteps f tr go) (acc : List β) (xs : List α) :
    tr acc xs = acc.reverse ++ xs.map f :=
  Proofs.map_tr_eq h acc xs

/-- In particular, the public call at counter zero agrees with MAP
and List.map, even on long inputs. -/
theorem count_map_eq (h : MapSteps f tr go) (xs : List α) (i : Nat) : go xs i = xs.map f :=
  Proofs.count_map_eq h xs i

theorem map_solution (f : α → β) :
    MapSteps f (fun a xs => a.reverse ++ xs.map f) (fun xs _ => xs.map f) := by
  constructor <;> simp [List.append_assoc]

theorem concat_eq (xs : List (List α)) : xs.foldr (· ++ ·) [] = xs.flatten := by
  induction xs <;> simp_all

theorem all_eq (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e && r) true = xs.all p :=
  Proofs.all_eq p xs

theorem any_eq (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e || r) false = xs.any p :=
  Proofs.any_eq p xs

theorem all_set (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e && r) true = true ↔ ∀ x ∈ xs, p x = true := by
  rw [all_eq, List.all_eq_true]

theorem any_set (p : α → Bool) (xs : List α) :
    xs.foldl (fun r e => p e || r) false = true ↔ ∃ x ∈ xs, p x = true := by
  rw [any_eq, List.any_eq_true]

theorem filter_eq (g : List α → List α) (p : α → Bool) (nil : g [] = [])
    (cons : ∀ x xs, g (x :: xs) = if p x then x :: g xs else g xs)
    (l : List α) : g l = l.filter p := by
  induction l <;> simp_all [List.filter_cons]

theorem partition_eq (p : α → Bool) (l : List α) :
    (l.filter p, l.filter (fun x => !p x)) = l.partition p :=
  List.partition_eq_filter_filter.symm

/-- HOL4 represents reversePartition and compensates by reversing
the argument to the inline definition of partition. -/
theorem partition_hol (p : α → Bool) (l : List α) :
    Sorting.part p l.reverse [] [] = l.partition p := by
  rw [Sorting.part_eq, List.reverse_reverse, List.append_nil, List.append_nil, partition_eq]

theorem splitAtAcc_eq {g : List α → Nat → List α → List α × List α} (h : SplitSteps g)
    (a : List α) (n : Nat) (l : List α) : g a n l = (a.reverse ++ l.take n, l.drop n) :=
  Proofs.splitAtAcc_eq h a n l

theorem split_solution : SplitSteps (α := α) (fun a n l => (a.reverse ++ l.take n, l.drop n)) := by
  refine ⟨by simp, ?_⟩
  intro a n x xs
  cases n <;> simp [List.append_assoc]

theorem splitAt_eq {g : List α → Nat → List α → List α × List α} (h : SplitSteps g)
    (n : Nat) (l : List α) : g [] n l = (l.take n, l.drop n) :=
  splitAtAcc_eq h [] n l

theorem genlist_eq (g : Nat → List α) (mk : Nat → α) (zero : g 0 = [])
    (succ : ∀ n, g (n + 1) = g n ++ [mk n]) (n : Nat) :
    g n = (List.range n).map mk := by
  induction n <;> simp_all [List.range_succ]

theorem replicate_eq (g : Nat → List α) (x : α) (zero : g 0 = [])
    (succ : ∀ n, g (n + 1) = x :: g n) (n : Nat) : g n = List.replicate n x := by
  induction n <;> simp_all [List.replicate_succ]

/-- HOL4 LUPDATE receives e n xs. Both targets leave an out-of-range update unchanged. -/
theorem update_eq (g : List α → Nat → α → List α) (nil : ∀ n e, g [] n e = [])
    (cons : ∀ x xs n e, g (x :: xs) n e = if n = 0 then e :: xs else x :: g xs (n - 1) e)
    (xs : List α) (n : Nat) (e : α) : g xs n e = xs.set n e :=
  Proofs.update_eq g nil cons xs n e

theorem update_outside (g : List α → Nat → α → List α) (nil : ∀ n e, g [] n e = [])
    (cons : ∀ x xs n e, g (x :: xs) n e = if n = 0 then e :: xs else x :: g xs (n - 1) e)
    (xs : List α) (n : Nat) (e : α) (h : xs.length ≤ n) : g xs n e = xs :=
  (update_eq g nil cons xs n e).trans (List.set_eq_of_length_le h)

/-- The correct fallback consults the original position i. -/
theorem update_index (xs : List α) (n : Nat) (e : α) (i : Nat) :
    (xs.set n e)[i]? = if i = n ∧ n < xs.length then some e else xs[i]? := by
  by_cases h : n < xs.length
  · simp [List.getElem?_set, h, eq_comm]
  · simp [List.set_eq_of_length_le (Nat.le_of_not_gt h), h]

/-- The fallback in List.list_update_index reads position e. Even when
both positions are in range, the law fails on every list of length at least two. -/
theorem list_update_index_iff (xs : List Nat) :
    (∀ i n e : Nat, i < xs.length → n < xs.length →
      (xs.set n e)[i]? = if i = n ∧ n < xs.length then some e else xs[e]?) ↔ xs.length ≤ 1 :=
  Proofs.list_update_index_iff xs

theorem index_eq {μ : Type} (view : μ ≃ Option α) (g : List α → Nat → μ)
    (nil : ∀ n, g [] n = view.symm none)
    (cons : ∀ x xs n, g (x :: xs) n = if n = 0 then view.symm (some x) else g xs (n - 1))
    (xs : List α) (n : Nat) : view (g xs n) = xs[n]? :=
  Proofs.index_eq view g nil cons xs n

/-- Specialization to the allocated source datatype. No new option carrier is installed. -/
theorem index_maybe {old : List Core.TypeCtor} {D : Core.TypeModel}
    (m : (Structural.Maybe.group old).Realizes D) (δ : Core.TyEnv 1)
    (g : List (δ 0).carrier → Nat → Structural.Maybe.Value D δ)
    (nil : ∀ n, g [] n = Structural.Maybe.pack m δ none)
    (cons : ∀ x xs n, g (x :: xs) n =
      if n = 0 then Structural.Maybe.pack m δ (some x) else g xs (n - 1))
    (xs : List (δ 0).carrier) (n : Nat) :
    Structural.Maybe.unpack m δ (g xs n) = xs[n]? :=
  index_eq (Structural.Maybe.view m δ) g nil cons xs n

theorem find_eq {μ : Type} (view : μ ≃ Option α) (p : α → Bool) (g : List α → μ)
    (nil : g [] = view.symm none)
    (cons : ∀ x xs, g (x :: xs) = if p x then view.symm (some x) else g xs)
    (xs : List α) : view (g xs) = xs.find? p :=
  Proofs.find_eq view p g nil cons xs

theorem findIndices_aux (g : Nat → List α → List Nat) (p : α → Bool) (nil : ∀ i, g i [] = [])
    (cons : ∀ i x xs, g i (x :: xs) = if p x then i :: g (i + 1) xs else g (i + 1) xs)
    (i : Nat) (xs : List α) : g i xs = (indices p xs).map (i + ·) :=
  Proofs.findIndices_aux g p nil cons i xs

theorem findIndices_eq (g : Nat → List α → List Nat) (p : α → Bool) (nil : ∀ i, g i [] = [])
    (cons : ∀ i x xs, g i (x :: xs) = if p x then i :: g (i + 1) xs else g (i + 1) xs)
    (xs : List α) : g 0 xs = indices p xs ∧ (g 0 xs).head? = (indices p xs).head? := by
  simp [findIndices_aux g p nil cons]

theorem mem_indices (p : α → Bool) (xs : List α) (i : Nat) :
    i ∈ indices p xs ↔ ∃ x, xs[i]? = some x ∧ p x = true :=
  Proofs.mem_indices p xs i

theorem first_index (p : α → Bool) (xs : List α) :
    (indices p xs).head? = xs.findIdx? p :=
  Proofs.first_index p xs

theorem zip_eq (g : List α → List β → List (α × β))
    (left : ∀ r, g [] r = []) (right : ∀ l, g l [] = [])
    (cons : ∀ x xs y ys, g (x :: xs) (y :: ys) = (x, y) :: g xs ys)
    (l : List α) (r : List β) : g l r = l.zip r := by
  induction l generalizing r <;> cases r <;> simp_all

theorem unzip_eq (g : List (α × β) → List α × List β) (nil : g [] = ([], []))
    (cons : ∀ x y xs, g ((x, y) :: xs) = (x :: (g xs).1, y :: (g xs).2))
    (l : List (α × β)) : g l = (l.map Prod.fst, l.map Prod.snd) :=
  Proofs.unzip_eq g nil cons l

end Silmaril.Logic.Lem.Library.Lists.Equations
