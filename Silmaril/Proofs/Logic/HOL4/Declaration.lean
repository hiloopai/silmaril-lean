module

public import Silmaril.Logic.HOL4.Declaration.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic.HOL4
variable {O : TypeOps} {S : Signature O} (f : FreshName S) (M : Model S)

theorem reduct_assign (s : Scheme O) (v : s.Meaning M.families) :
    (f.assign s M v).reduct (f.inclusion s) = M := by
  unfold Model.reduct FreshName.assign
  congr 1
  funext q t h
  have ne : q ≠ f.key := by rintro rfl; simp [f.fresh] at h
  exact dite_eq_right ne

private theorem closed_cast {A B : Ty O 0} (h : A = B) (t : Term S [] A) :
    HEq ((cast (congrArg (Term S []) h) t).closed M) (t.closed M) := by cases h; rfl

theorem ref_give (a : Ty O 0) (x : Value M.families a) :
    (f.ref a).closed (f.give a M x) = x := by
  unfold FreshName.ref
  apply eq_of_heq
  apply (closed_cast _ (Fam.subst_ground a Fin.elim0) _).trans
  simp only [Term.closed, Term.denote, FreshName.give, FreshName.assign, dite_true]
  exact eqRec_heq _ _

end Silmaril.Proofs.Logic.HOL4
