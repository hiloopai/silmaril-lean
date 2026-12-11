module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Traversal.All.Body

/-! # Certifying the actual higher-order argument of a recursive call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All
open Core Elaboration Library.Lists

theorem body_value {w : World} (f : Fold.Resolved w .left) (c : Conj w)
    (law : ∀ a b, c.value Fin.elim0 a b = (a && b)) (δ : TyEnv 1) (p : (δ 0).carrier → Bool)
    (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (body f c) δ p xs = xs.all p :=
  Proofs.eval f c law δ p xs

theorem inlined_value {w : World} (f : Fold.Resolved w .left) (on : w.rules.isSome)
    (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (inlined f) δ p xs = xs.all p :=
  Proofs.eval_inlined f on δ p xs

/-- Certify the saved left fold and the actual reference to it. Only
an unexpanded conjunction requires evaluation on the four Boolean inputs. -/
def check? (w : World) (on : w.rules.isSome) : Option (Resolved w) := do
  let g ← Inline.Check.resolve w key (ty elem)
  let f ← Fold.check? w on .left
  if let some ⟨eq⟩ := g.check w.symbolEq (inlined f) then
    return ⟨g, fun δ p xs =>
      (congrFun (congrFun (congrFun eq.symm δ) p) xs).trans (inlined_value f on δ p xs)⟩
  let c : Conj w ← Inline.Check.resolve w ["Bool", "&&"] _
  let ⟨eq⟩ ← g.check w.symbolEq (body f c)
  let op : Bool → Bool → Bool := c.value Fin.elim0
  if h : ∀ x y, op x y = (x && y) then
    return ⟨g, fun δ p xs =>
      (congrFun (congrFun (congrFun eq.symm δ) p) xs).trans (body_value f c h δ p xs)⟩
  else none

variable {w : World} (g : Resolved w) (δ : TyEnv 1) (xs : List (δ 0).carrier)

/-- Outside the input list the recursive argument can have arbitrary
values. This locality conclusion is derived for the linked symbol. -/
theorem local_on {p q : (δ 0).carrier → Bool} (same : ∀ x ∈ xs, p x = q x) :
    g.val.value δ p xs = g.val.value δ q xs := by
  have eq : xs.all p = xs.all q := by rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]; grind
  exact (g.property δ p xs).trans (eq.trans (g.property δ q xs).symm)

theorem after {v : World} (e : Extension w v) (p : (δ 0).carrier → Bool) :
    v.lookup key = some ⟨_, e.hom _ g.val.sym⟩ ∧
      v.runtimeAt e.types_eq _ (e.hom _ g.val.sym) δ p xs = xs.all p :=
  ⟨e.lookup g.val.found, (congrFun (congrFun (congrFun (congrFun (congrFun e.runtime_reduct _)
    g.val.sym) δ) p) xs).trans (g.property δ p xs)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All
