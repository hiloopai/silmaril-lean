module

public import Silmaril.Logic.Lem.Library.Lists.Index.Continuation
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Value
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Nth
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Link
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Identify the two exports, the recursive equations, and the missing cases of foreign selectors. -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Recursion.Spine
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool) (q : Compiled (arms isa))

include q in
theorem targets_iff (N : @Model (types isa) (Recursion.Spine.decl indexType)) :
    letI := types isa
    (arms isa).Targets (world isa).lists ((runtime isa).sum N) ↔ N = solution isa := by
  let _ := types isa
  exact ((arms isa).targets_iff (world isa).lists ((runtime isa).sum N) (lists_std isa)).trans
    ((q.implements _ _ _ _ (data_std isa) (lists_std isa) N).trans (by rw [implements isa q]; rfl))

variable (δ : TyEnv 1)

private theorem exported (b : IndexBody isa) : index isa b δ = @Term.value _ (types isa) _ _ (runtime isa) b δ :=
  by cases isa <;> lem_rfl

theorem index_value : index isa (body isa q) δ = fun xs n => rep isa δ xs[n]? := by
  rw [exported]
  exact (congrFun (congrFun (congrFun (implements isa q).symm _) .fresh) δ)

theorem nth_value : nth isa (body isa q) δ = Extra.nth (δ 0).point := by
  funext xs n
  rw [nth_index, ← exported, index_value, Equiv.symm_apply_apply]
  rfl

theorem el_total {α} (hd : List α → α) (hh : ∀ x xs, hd (x :: xs) = x) (xs : List α) (n : Nat) :
    Extra.el hd n xs = Extra.nth (hd []) xs n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [Extra.el, Extra.nth, hh]
  | succ n ih => cases xs <;> simp [Extra.el, ih, Extra.nth]

theorem isabelle_total {α} (g : List α → Nat → α)
    (z : ∀ x xs, g (x :: xs) 0 = x) (s : ∀ x xs n, g (x :: xs) (n+1) = g xs n)
    (xs : List α) (n : Nat) :
    g xs n = Extra.nth (g [] (n - xs.length)) xs n := by
  induction xs generalizing n with
  | nil => simp [Extra.nth]
  | cons x xs ih =>
    cases n with
    | zero => simp [z, Extra.nth]
    | succ n => simpa [s, Extra.nth] using ih n

private theorem rebase {t r u fs t' r' v gs k sc} {a : Build t r u fs} {b : Build t' r' v gs}
    (hw : a.world = b.world) (hr : a.exports = b.exports) (eq : b.world.types = u.types)
    (x : Shallow.Value b k sc) : ∃ y : Shallow.Value a k sc,
      y.key = x.key ∧ y.apply = b.world.runtimeAt eq _ x.symbol := by
  cases a
  cases b
  dsimp only at hw hr
  cases hw
  cases hr
  exact ⟨⟨x.key, x.resolves, x.symbol, x.found⟩, rfl, rfl⟩

private theorem canonical (b : IndexBody isa) :
    (indexRef isa b).key = ["List", "index"] ∧ (nthRef isa b).key = ["List_extra", "nth"] := by
  constructor <;> cases isa <;> lem_rfl

theorem exported_values : ∃
    (ok : (Elaboration.linkAfter (project isa).prepared.hooks (project isa).development files.val).toOption.isSome),
    let d := files.resume (project isa) ok
    Standard.linkAfter (project isa) _ = .ok d ∧
    ∃ (i : Shallow.Value d.development ["List", "index"] ⟨1, indexType⟩)
      (j : Shallow.Value d.development ["List_extra", "nth"] ⟨1, nthType⟩),
      i.key = ["List", "index"] ∧ j.key = ["List_extra", "nth"] ∧
      ∀ (δ : TyEnv 1) (xs : List (δ 0).carrier) (n : Nat),
        i.apply δ xs n = rep isa δ xs[n]? ∧ j.apply δ xs n = xs[n]?.getD (δ 0).point := by
  obtain ⟨q, ok, linked, hw, hr⟩ := linked_ok isa
  let b := body isa q
  obtain ⟨i, ki, hi⟩ := rebase hw hr (finalTypes isa b) (indexRef isa b)
  obtain ⟨j, kj, hj⟩ := rebase hw hr (finalTypes isa b) (nthRef isa b)
  refine ⟨ok, linked, i, j, ki.trans (canonical isa b).1, kj.trans (canonical isa b).2, fun δ xs n => ?_⟩
  rw [hi, hj]
  change index isa b δ xs n = _ ∧ nth isa b δ xs n = _
  rw [show b = body isa q from rfl, index_value, nth_value]
  exact ⟨rfl, rfl⟩

theorem isabelle_index (g : List (δ 0).carrier → Nat → Option (δ 0).carrier) :
    (∀ xs n, index isa (body isa q) δ xs n = rep isa δ (g xs n)) ↔
      (∀ n, g [] n = none) ∧ (∀ x xs, g (x :: xs) 0 = some x) ∧
        (∀ x xs n, g (x :: xs) (n+1) = g xs n) := by
  rw [index_value]
  constructor
  · intro h
    have eq (xs) (n) : g xs n = xs[n]? := (rep isa δ).injective (h xs n).symm
    simp only [eq]
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · rintro ⟨e, z, s⟩ xs n
    induction xs generalizing n with
    | nil => rw [e]; rfl
    | cons x xs ih =>
      cases n with
      | zero => rw [z]; rfl
      | succ n => rw [s]; exact ih n

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
