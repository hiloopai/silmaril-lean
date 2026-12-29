module

public import Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Compile.ImportOrder
open Silmaril.Wasm.Wax.Full.Lower

private def bare (f : Target.Text.ModuleField) : Guard × Target.Text.ModuleField := ([], f)

private theorem flatMapFields (xs : List Row) (a : Row → Target.Text.ModuleField)
    (h : ∀ r, flattenGuardedField (a r) [] 0 = ([bare (a r)], 0)) :
    flattenGuarded (xs.map a) [] 0 = ((xs.map a).map bare, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, flattenGuarded, h, ih]; rfl

/-- The whole unguarded partition is one run, consumed in the first rebuild step. -/
private theorem rebuild (fs : List Target.Text.ModuleField) :
    reorderGuarded.rebuild (fs.map bare) (fs.map bare).length = fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    have ht : (List.map bare fs).takeWhile (fun p => sameGuard [] p.1) = fs.map bare := by
      induction fs with
      | nil => rfl
      | cons x xs ih => exact congrArg (bare x :: ·) ih
    rw [List.map_cons, List.length_cons, reorderGuarded.rebuild]
    simp [bare, sameGuard] at ht ⊢
    have drop : (fs.map bare).drop fs.length = [] := List.drop_eq_nil_of_le (by simp)
    simp [ht, Function.comp_def, bare, drop, reorderGuarded.wrap]
    cases fs <;> rfl

variable (g : String) (xs : List Row)

public theorem reorder (c : Bool) :
    reorderGuarded (defined g :: block c xs) = (staged c g xs).fields := by
  have hs := flatMapFields xs single (by intros; rfl)
  have he := flatMapFields (xs.filter Row.visible) sibling (by intros; rfl)
  have hd : flattenGuardedField (defined g) [] 0 = ([bare (defined g)], 0) := rfl
  have hg : flattenGuardedField (group xs) [] 0 = ([bare (group xs)], 0) := rfl
  have hi : reorderGuardedNeeded (defined g :: group xs :: (xs.filter Row.visible).map sibling) = true := by
    simp only [reorderGuardedNeeded, flattenGuarded, hd, hg, he, List.cons_append,
      List.nil_append, List.foldl_cons]
    generalize xs.filter Row.visible = ys
    induction ys with
    | nil => rfl
    | cons r ys ih => exact ih
  cases c
  · cases xs with
    | nil => rfl
    | cons r rs =>
      have hn : reorderGuardedNeeded (defined g :: (r :: rs).map single) = true := by
        simp only [reorderGuardedNeeded, flattenGuarded, hd, hs, List.cons_append, List.nil_append]
        clear hs he hg hi
        induction rs generalizing r with
        | nil => rfl
        | cons t rs ih => exact ih t
      simp only [reorderGuarded, block, staged, Bool.false_eq_true, ↓reduceIte, hn, Bool.not_true,
        flattenGuarded, hd, hs, List.cons_append, List.nil_append]
      apply Eq.trans _ (rebuild _)
      congr 2 <;> simp [bare, single, defined, isImportField, Function.comp_def, List.filter_map]
  · simp only [reorderGuarded, block, staged, ↓reduceIte, hi, Bool.not_true, Bool.false_eq_true,
      flattenGuarded, hd, hg, he, List.cons_append, List.nil_append]
    apply Eq.trans _ (rebuild _)
    congr 2 <;> simp [bare, group, sibling, defined, isImportField, Function.comp_def, List.filter_map]

private theorem items (f : Located ImportDecl →
    Except String (String × Option String × Target.Text.ImportDesc))
    (h : ∀ r, f (decl r) = .ok (r.name, some r.name, .global ⟨false, .i32⟩)) :
    (xs.map decl).mapM f =
      .ok (xs.map fun r => (r.name, some r.name, .global ⟨false, .i32⟩)) := by
  induction xs with
  | nil => rfl
  | cons r xs ih => rw [List.map_cons, List.mapM_cons, h, ih]; rfl

private theorem exportsOf (f : Located ImportDecl → Except String (List Target.Text.ModuleField))
    (h : ∀ r, f (decl r) = .ok (if r.visible then [sibling r] else [])) :
    (xs.map decl).flatMapM f = .ok ((xs.filter Row.visible).map sibling) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.map_cons, List.flatMapM_cons, h, ih]
    cases hv : r.visible <;> simp [hv] <;> rfl

private abbrev Fields := List Target.Text.ModuleField

private theorem singles (z : Fields × Fields)
    (f : Located ImportDecl → Fields × Fields → Except String (ForInStep (Fields × Fields)))
    (h : ∀ r s, f (decl r) s = .ok (.yield (s.1 ++ [single r], s.2))) :
    forIn (xs.map decl) z f = .ok (z.1 ++ xs.map single, z.2) := by
  induction xs generalizing z with
  | nil => simp; rfl
  | cons r xs ih =>
    rw [List.map_cons, List.forIn_cons, h]
    change forIn (xs.map decl) (z.1 ++ [single r], z.2) f = _
    rw [ih]; simp

public theorem lowerBlock (C : FieldCtx) (s : FieldState) :
    (lowerFields C [sourceBlock xs] s).map (fun t => (t.out, t.name)) =
      .ok (s.out ++ block (grouped C xs) xs, s.name) := by
  simp only [sourceBlock, Located.noLoc, lowerFields, lowerFieldsRec, lowerLocatedRec, lowerField,
    List.length_map, grouped, block]
  split
  · rw [items xs, exportsOf xs]
    · rename_i h; simp only [h, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      with_unfolding_all rfl
    · rintro ⟨_, v⟩; cases v <;> with_unfolding_all rfl
    · rintro ⟨_, v⟩; cases v <;> with_unfolding_all rfl
  · rw [singles xs]
    · rename_i h; simp only [h]; simp
      with_unfolding_all rfl
    · rintro ⟨_, v⟩ s
      have aux : s.2 ++ [] ++ [] = s.2 := by simp
      conv => rhs; arg 1; arg 1; arg 2; rw [← aux]
      cases v <;> with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder
