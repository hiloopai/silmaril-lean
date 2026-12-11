module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
open Core Elaboration Equations Literals Ordered
open Standard.VerifiedTargets.Emitted
variable {w : World} (on : w.rules.isSome) {T : Inputs w}
set_option maxRecDepth 4096

private theorem tag (o : Ordering) {d} {Γ : Ctx 1 d} (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (Lex.tag T o).eval w.runtime δ ρ = Lex.labels T o :=
  Lex.named o ⟨(T.ctor o).val, (T.ctor o).property⟩

include on in
theorem compare (g : Generic T) (lt eq : Closed w (Basic.cmpTy .nat))
    (less : value lt = Scalar.Comparison.lt.eval (α := Nat)) (equal : Recursion.Ranked.Equality w eq) :
    value (applied g lt eq) = fun x y => Lex.labels T (natCmp x y) := by
  let _ := w.types
  change w.runtime _ g.sym nums (value lt) (value eq) = _
  rw [g.agrees, less]
  simp only [generic, Comparison.cond, Term.value, Term.eval, Term.eval_map, w.dataLaw on, tag]
  funext x y
  change Nat at x y
  change (if decide (x < y) then Lex.labels T .lt else if (show Bool from value eq x y)
    then Lex.labels T .eq else Lex.labels T .gt) = Lex.labels T (natCmp x y)
  have iff : (show Bool from value eq x y) = true ↔ x = y := equal x y
  simp only [decide_eq_true_eq, iff]
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, natCmp, Nat.compare_eq_lt.mpr h]
  · simp [natCmp]
  · simp [not_lt.mpr h.le, h.ne', natCmp, Nat.compare_eq_gt.mpr h]

variable {d} {Γ : Ctx 1 d} (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ)

private theorem ident {a : Ty 1} (z : w.frag.Const ⟨1,a⟩) :
    letI := w.types
    (Lists.Inline.Literal.ident a z).eval w.runtime δ ρ = w.runtime _ z δ :=
  letI := w.types
  eq_of_heq ((Ref.mk ⟨1,a⟩ z Ty.param).eval_term a.subst_id w.runtime δ ρ)

variable {key} (q : Consumer.Checked w key)

include on in
theorem selected (f : Selected q) (z : Bool) (D : @Val 1 w.types δ (ord Var)) :
    w.runtime _ f.sym δ z D = q.consumer.value δ D.1 := by
  let _ := w.types
  rw [f.agrees]
  simp only [setCmp, Term.value, Term.eval, first]
  erw [ident, Classes.Dictionary.project_eval w.runtime δ _ _ (w.dataLaw on)]
  rfl

include on in
theorem sorter (f : Lists.Sorting.Check.SortingRef w "insertSortBy") (D : @Val 1 w.types δ (ord Var)) :
    @Term.value _ w.types _ _ w.runtime (sort f) δ D = Lists.Sorting.insertSortBy D.2.2.1 := by
  let _ := w.types
  simp only [sort, Term.value, Term.eval, weak]
  erw [ident, Classes.Dictionary.project_eval w.runtime δ _ _ (w.dataLaw on)]
  exact congrFun (f.property δ) D.2.2.1

include on in
theorem isa (u : Symbol w .ordered) (z : Bool) (D : @Val 1 w.types δ (ord Var)) :
    @Term.value _ w.types _ _ w.runtime (isaBody u) δ z D = w.runtime _ u.sym δ D.2.2.1 := by
  let _ := w.types
  simp only [isaBody, Term.value, Term.eval, weak]
  erw [ident, Classes.Dictionary.project_eval w.runtime δ _ _ (w.dataLaw on)]
  rfl

theorem hol (s : Lists.Inline.Check.Symbol w ["Sorting", "sort"] sortTy) (u : Symbol w .toList)
    (z : Bool) (D : @Val 1 w.types δ (ord Var)) (x : @Val 1 w.types δ Pred) :
    @Term.value _ w.types _ _ w.runtime (holBody s u) δ z D x = s.value δ D (w.runtime _ u.sym δ z x) := by
  let _ := w.types
  simp only [holBody, Term.value, Term.eval]
  erw [ident, ident]; rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
