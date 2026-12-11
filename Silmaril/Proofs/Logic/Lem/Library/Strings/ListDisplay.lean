module
public import Silmaril.Logic.Lem.Library.Strings.ListDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.ListDisplay.Defs

/-! # Recover the curried fold in Show and identify its delimiter -/

namespace Silmaril.Logic.Lem.Library.Strings.ListDisplay.Proofs
open Core Shallow Scalar
set_option maxRecDepth 40000
attribute [local irreducible] linked Source.before Source.append Source.quote aux display client
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

variable (δ : TyEnv 1) (g : (δ 0).carrier → Bytes) (xs : List (δ 0).carrier)

-- The cons arm shadows the name of its list parameter. Its head
-- feeds the formatter, the stored tail chooses the singleton branch.
private abbrev State (α : Type) := List α × ((α → Bytes) → List α → Bytes)
private def fold {α : Type} (xs : List α) : State α :=
  xs.foldr (fun x (p : State α) =>
    (x :: p.1, fun k _ => if (if p.1.isEmpty then true else false) then k x
      else Source.append t on (k x) (Source.append t on [59, 32] (p.2 k p.1))))
    ([], fun _ _ => [])

private theorem read : (aux t on).apply δ g xs = (fold t on xs).2 g xs := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem bracket : (display t on).apply δ g xs =
    Source.append t on [91] (Source.append t on ((aux t on).apply δ g xs) [93]) := by
  rcases on with rfl | rfl <;> lem_rfl

private def strings : TyEnv 1 := fun _ => @Ty.denote 0 Source.D Fin.elim0 string
private theorem uses (ys : List Bytes) : (client t on).apply Fin.elim0 ys =
    (display t on).apply strings ((Source.quote t on).apply Fin.elim0) ys := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem fold_eq {α : Type} (xs input : List α) (g : α → Bytes) :
    (fold t on xs).2 g input = [59, 32].intercalate (xs.map g) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rw [List.map_cons, List.map_nil, List.intercalate_singleton]; rfl
    | cons y ys =>
      let rest := fold t on (y :: ys)
      change Source.append t on (g x) (Source.append t on [59, 32] (rest.2 g rest.1)) = _
      rw [Source.append_eq, Source.append_eq, show rest.2 g rest.1 = _ from ih rest.1,
        List.map_cons, List.map_cons, List.map_cons, List.intercalate_cons_cons, List.append_assoc]

public theorem aux_eq : (aux t on).apply δ g xs = [59, 32].intercalate (xs.map g) := by
  rw [read, fold_eq]

public theorem display_eq : (display t on).apply δ g xs =
    [91] ++ [59, 32].intercalate (xs.map g) ++ [93] := by
  rw [bracket, aux_eq t on δ g xs, Source.append_eq, Source.append_eq]; rfl

public theorem client_eq (ys : List Bytes) : (client t on).apply Fin.elim0 ys = formatted ys := by
  have h : (Source.quote t on).apply Fin.elim0 = fun (s : Bytes) => 34 :: (s ++ [34]) :=
    funext (Source.quote_eq t on)
  erw [uses, display_eq t on strings ((Source.quote t on).apply Fin.elim0) ys, h]; rfl

public theorem realized : spec.Realized (linked t on).development.world.frame := by
  have k : (client t on).key = spec.key := by rcases on with rfl | rfl <;> lem_rfl
  exact (Numbers.Op.realized_iff (e := spec) (client t on) k).mpr (funext (client_eq t on))

public theorem collision (x y : Bytes) : (client t on).apply Fin.elim0 [x ++ [34, 59, 32, 34] ++ y] =
    (client t on).apply Fin.elim0 [x, y] := by
  have eq : formatted [x ++ [34, 59, 32, 34] ++ y] = formatted [x, y] := by
    simp [formatted, List.intercalate_cons_cons, List.append_assoc]
  exact (client_eq t on _).trans (eq.trans (client_eq t on _).symm)

private def inner (xs : List Bytes) : Bytes :=
  [59, 32].intercalate (xs.map (fun s => 34 :: (s ++ [34])))

private theorem inner_cons (x : Bytes) (xs : List Bytes) :
    inner (x :: xs) = 34 :: (x ++ (34 :: if xs.isEmpty then [] else 59 :: 32 :: inner xs)) := by
  cases xs <;> simp [inner, List.intercalate_cons_cons, List.append_assoc]

private theorem split_quote (x y a b : Bytes) (hx : 34 ∉ x) (hy : 34 ∉ y)
    (eq : x ++ 34 :: a = y ++ 34 :: b) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons c x ih =>
    cases y with
    | nil => exact (hx (by simp [(List.cons.inj eq).1])).elim
    | cons d y =>
      simp only [List.mem_cons, not_or] at hx hy
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := ih y hx.2 hy.2 tail
      exact ⟨rfl, rfl⟩

private theorem inner_inj (xs ys : List Bytes) (hx : ∀ x ∈ xs, 34 ∉ x) (hy : ∀ y ∈ ys, 34 ∉ y)
    (eq : inner xs = inner ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => rw [inner_cons] at eq; cases eq
  | cons x xs ih =>
    cases ys with
    | nil => rw [inner_cons] at eq; cases eq
    | cons y ys =>
      rw [inner_cons, inner_cons] at eq
      obtain ⟨rfl, tail⟩ := split_quote _ _ _ _ (hx x (by simp)) (hy y (by simp)) (List.cons.inj eq).2
      apply congrArg (x :: ·)
      apply ih ys (fun z h => hx _ (.tail _ h)) (fun z h => hy _ (.tail _ h))
      cases xs <;> cases ys <;> simp_all only [List.isEmpty_cons, List.isEmpty_nil,
        Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and, reduceCtorEq]

public theorem formatted_inj (xs ys : List Bytes) (hx : ∀ x ∈ xs, 34 ∉ x) (hy : ∀ y ∈ ys, 34 ∉ y)
    (eq : formatted xs = formatted ys) : xs = ys := by
  apply inner_inj xs ys hx hy
  change [91] ++ inner xs ++ [93] = [91] ++ inner ys ++ [93] at eq
  simpa using eq

end Silmaril.Logic.Lem.Library.Strings.ListDisplay.Proofs
