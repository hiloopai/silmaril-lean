module

public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core TupleShape
open Elaboration.Shape (TypeLayout)
variable {n m l : Nat}

private theorem ofFn_inj {f g : Fin m → Ty n} (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  simpa using congrArg (fun xs : List (Ty n) => xs[i.val]?) h

-- At fixed arity, equality of right-associated products determines
-- each of their components, even when the last is itself a product.
private theorem nest_inj {xs ys : List (Ty n)} {x y : Ty n} (len : xs.length = ys.length)
    (eq : nest Ty.prod x xs = nest Ty.prod y ys) : x :: xs = y :: ys := by
  induction xs generalizing ys x y with
  | nil => cases ys <;> simp_all [nest]
  | cons a as ih =>
    cases ys with
    | nil => cases len
    | cons b bs =>
      obtain ⟨rfl, e⟩ := Ty.prod.inj eq
      exact congrArg (List.cons x) (ih (Nat.succ.inj len) e)

private theorem tuple_inj {xs ys : List (Ty n)} (len : xs.length = ys.length) (wide : 2 ≤ xs.length)
    (eq : lower (tuple xs) = lower (tuple ys)) : xs.map lower = ys.map lower := by
  rcases xs with _ | ⟨x, _ | ⟨a, as⟩⟩ <;> try contradiction
  have right : 2 ≤ ys.length := len ▸ wide
  rcases ys with _ | ⟨y, _ | ⟨b, bs⟩⟩ <;> try contradiction
  rw [lower_tuple, lower_tuple] at eq
  exact nest_inj (by simpa using len) eq

private theorem named_inj (c : TypeCtor) {v w : Fin c.numArity → Nat} {f g : Fin c.arity → Ty n}
    (eq : lower (.named c v f) = lower (.named c w g)) :
    v = w ∧ ∀ i, lower (f i) = lower (g i) := by
  by_cases tag : tagged c
  · obtain ⟨head, wide⟩ := of_decide_eq_true tag
    have no : c.numArity = 0 := congrArg TypeCtor.numArity head
    refine ⟨funext fun i => (i.cast no).elim0, ?_⟩
    simp only [lower, rebuild, tag, ↓reduceIte] at eq
    let xs := List.ofFn fun i => lower (f i)
    let ys := List.ofFn fun i => lower (g i)
    have wx : 3 ≤ xs.length := by simpa [xs] using wide
    have wy : 3 ≤ ys.length := by simpa [ys] using wide
    have len : xs.length = ys.length := by simp [xs, ys]
    have same : xs = ys := by
      generalize ex : List.ofFn (fun i => lower (f i)) = as at eq
      generalize ey : List.ofFn (fun i => lower (g i)) = bs at eq
      simp only [xs, ys, ex, ey] at wx wy len ⊢
      rcases as with _ | ⟨x, _ | ⟨a, _ | ⟨b, ts⟩⟩⟩ <;> try contradiction
      rcases bs with _ | ⟨y, _ | ⟨d, _ | ⟨e, us⟩⟩⟩ <;> try contradiction
      exact nest_inj (Nat.succ.inj len) eq
    exact congrFun (ofFn_inj same)
  · simp only [lower, rebuild, ite_eq_right tag] at eq
    obtain ⟨_, v, f⟩ := Ty.named.inj eq
    exact ⟨eq_of_heq v, congrFun (eq_of_heq f)⟩

-- Aliases can drop parameters. Recurse through the template itself
-- so that only the slots actually used need agree after lowering.
private theorem template_inj (t : Numeric.Ty m l) {ν μ : Numeric.Assignment l}
    {f g : Fin m → Ty n} (agree : ∀ i, lower (f i) = lower (g i) → f i = g i)
    (eq : lower ((t.erase ν).subst f) = lower ((t.erase μ).subst g)) :
    (t.erase ν).subst f = (t.erase μ).subst g := by
  induction t with
  | param i => exact agree i eq
  | bool | nat => rfl
  | list _ ih => exact congrArg Ty.list (ih (Ty.list.inj eq))
  | prod a b i j =>
    obtain ⟨x, y⟩ := Ty.prod.inj eq
    simp only [Numeric.Ty.erase, Ty.subst, i x, j y]
  | arr a b i j =>
    obtain ⟨x, y⟩ := Ty.arr.inj eq
    simp only [Numeric.Ty.erase, Ty.subst, i x, j y]
  | named c v args ih =>
    obtain ⟨sizes, slots⟩ := named_inj c eq
    simp only [mappedArgs_eq] at slots
    simp only [Numeric.Ty.erase, Ty.specialize, Ty.subst]
    rw [sizes, funext fun i => ih i (slots i)]

variable {ns : Elaboration.Namespace} {ps : List String}
    {t : Surface.TypeNode} {a b : Ty ps.length} {R S : Surface.TypeNode → Ty ps.length → Prop}

theorem valid (h : TypeLayout ns ps R t a) : Valid a := by
  induction h with
  | clear _ h => exact (ordinary (clear_ordinary h)).1
  | paren _ ih | list _ _ ih => exact ih
  | arrow _ _ i j => exact Bool.and_eq_true_iff.mpr ⟨i, j⟩
  | named _ _ _ name _ _ _ ih => exact (valid_named name _ _).mpr ih
  | @binding _ _ _ _ k _ _ _ _ _ _ _ _ _ ih =>
    exact valid_subst ((Symbolic.valid_erase k.val _).mpr k.property.1) ih
  | tuple ks width _ ih =>
    apply (valid_tuple _).mpr
    simpa using And.intro width ih

private theorem clear_eq (h : clear a) (j : TypeLayout ns ps S t b) (eq : lower a = lower b) :
    a = b := by
  have same := (ordinary (clear_ordinary h)).2
  let x : Key a := ⟨b, valid j, eq.symm.trans same⟩
  exact (congrArg Subtype.val (x.eq_of_clear h)).symm

theorem annotation_unique (h : TypeLayout ns ps R t a) (j : TypeLayout ns ps S t b) (eq : lower a = lower b) :
    a = b := by
  induction h generalizing b with
  | clear _ cl => exact clear_eq cl j eq
  | paren ht ih =>
    cases j with
    | clear _ cl => exact (clear_eq cl (.paren ht) eq.symm).symm
    | paren hu => exact ih hu eq
  | arrow ht hu i jh =>
    cases j with
    | clear _ cl => exact (clear_eq cl (.arrow ht hu) eq.symm).symm
    | arrow hx hy => rw [i hx (Ty.arr.inj eq).1, jh hy (Ty.arr.inj eq).2]
  | list path ht ih =>
    cases j with
    | clear _ cl => exact (clear_eq cl (.list path ht) eq.symm).symm
    | list _ hu => rw [ih hu (Ty.list.inj eq)]
    | named table => simp [Elaboration.Shape.tableType, path] at table
    | binding _ _ table => simp [Elaboration.Shape.tableType, path] at table
  | named table miss hit name zero width ht ih =>
    cases j with
    | clear _ cl => exact (clear_eq cl (.named table miss hit name zero width ht) eq.symm).symm
    | list path _ => simp [Elaboration.Shape.tableType, path] at table
    | binding _ _ _ found => rw [miss] at found; cases found
    | named _ _ hit' _ _ _ hu =>
      cases Option.some.inj (hit.symm.trans hit')
      obtain ⟨sizes, slots⟩ := named_inj _ eq
      rw [sizes, funext fun i => ih i (hu i) (slots i)]
  | binding ok ks table hit args key width ht slots ih =>
    cases j with
    | clear _ cl =>
      exact (clear_eq cl (.binding ok ks table hit args key width ht slots) eq.symm).symm
    | list path _ => simp [Elaboration.Shape.tableType, path] at table
    | named _ miss => rw [miss] at hit; cases hit
    | binding _ _ _ hit' _ key' _ hu _ =>
      cases Option.some.inj (hit.symm.trans hit')
      cases key.unique key'
      exact template_inj _ (fun i => ih i (hu i)) eq
  | tuple ks width ht ih =>
    cases j with
    | clear _ cl => exact (clear_eq cl (.tuple ks width ht) eq.symm).symm
    | tuple js _ hu =>
      have same := tuple_inj (by simp) (by simpa using width) eq
      simp only [List.map_ofFn] at same
      rw [funext fun i => ih i (hu i) (congrFun (ofFn_inj same) i)]

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
