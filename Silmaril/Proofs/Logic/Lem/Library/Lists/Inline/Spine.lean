module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Spine.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Proofs
open Core Recursion.Spine

variable {F : Fragment} {I : TypeModel}

private theorem valid (M : Model F) (d : Op) (c : F.Const Cons.scheme)
    (impl : ∀ δ, M _ c δ = List.cons) :
    (armsIn d c).Valid (M.sum (solution d)) := by
  intro δ xs
  cases xs with
  | nil => cases d <;> rfl
  | cons x xs =>
    cases d <;> simp only [armsIn, binaryArms, Focus.At, Arms.value, Term.eval]
    · funext ys
      change expected .append (x :: xs) ys = M _ c δ x (expected .append xs ys)
      rw [impl]
      rfl
    · funext ys
      change expected .reverse (x :: xs) ys = expected .reverse xs (M _ c δ x ys)
      rw [impl]
      unfold expected
      erw [List.reverse_cons, List.append_assoc]
      rfl

theorem valueIn (M : Model F) (data : Hom Data.fragment F) (lists : Hom Core.Lists.fragment F)
    (hd : M.reduct data = Data.model) (hl : M.reduct lists = Core.Lists.model)
    {d : Op} {c : F.Const Cons.scheme} (impl : ∀ δ, M _ c δ = List.cons)
    {e : Arms F elt ty} (h : e = armsIn d c) (q : Compiled e) (δ : TyEnv 1) :
    (q.body data lists).value M δ = expected d := by
  subst e
  have v := (q.implements data lists _ M hd hl _).mp (valid M d c impl)
  exact congrFun (congrFun (congrFun v.symm _) .fresh) δ

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Proofs
