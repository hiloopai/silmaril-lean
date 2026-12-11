module

public import Silmaril.Logic.Lem.Recursion.Spine.Group
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Group
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Terms

/-! # Correctness at the original curried scheme -/

public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core

variable {n d l : Nat} {F : Fragment} {a b t : Ty n} {Γ : Ctx n d} {Δ : Ctx n l}
  {I : TypeModel} {δ : TyEnv n}

theorem Focus.at_ext (p : Focus a t) {u v : Val δ t} (h : ∀ xs, p.At xs u v) : u = v :=
  Proofs.at_ext p h

theorem Focus.at_diagonal (p : Focus a t) (f : List (Val δ a) → Val δ t) (xs : List (Val δ a)) :
    p.At xs (p.diagonal f) (f xs) :=
  Proofs.at_diagonal p f xs

theorem Focus.at_refl (p : Focus a t) (xs : List (Val δ a)) (u : Val δ t) : p.At xs u u := by
  induction p with
  | here => rfl
  | next _ _ ih => exact fun x => ih (u x)

/-- Agreement only on the smaller input suffices, including under
lambda abstraction and at arbitrary type instances of old symbols. -/
theorem Uses.eval {pos : Focus a t} {c : Context F a t Γ Δ} {u : Term (F.sum (decl t)) Γ b}
    {v : Term F Δ b} {mode} (h : Uses pos c u v mode) (N : Model (F.sum (decl t))) (η : Env δ Δ)
    (ok : pos.At (c.tail.eval N δ (c.ren.pull η)) (N _ (.inr .fresh) δ)
      (c.answer.eval (N.reduct Hom.left) δ η)) :
    related (c.tail.eval N δ (c.ren.pull η)) mode
      (u.eval N δ (c.ren.pull η)) (v.eval (N.reduct Hom.left) δ η) :=
  Proofs.eval h N η ok

variable {e : Arms F a t} (q : Compiled e) (M : Model F)

theorem Compiled.correct : q.implementation M = q.reference M :=
  Proofs.correct q M

/-- Construction by length descent supplies the source equations. -/
theorem Compiled.valid : e.Valid (M.sum (q.implementation M)) :=
  Proofs.valid q M

/-- With the old interpretation fixed, those equations determine the
entire exported function, including all the other arguments. -/
theorem Compiled.unique (N : Model (F.sum (decl t))) (h : e.Valid N) :
    N.reduct Hom.right = q.implementation (N.reduct Hom.left) :=
  Proofs.unique q N h

end Silmaril.Logic.Lem.Recursion.Spine
