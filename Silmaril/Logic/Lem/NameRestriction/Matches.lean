module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs

import Silmaril.Proofs.Logic.Lem.NameRestriction.Matches

/-! # Recovering typed pattern binders from compiled matches -/

public section
namespace Silmaril.Logic.Lem.NameRestriction
open Core Pattern Elaboration
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {n d : Nat}
    {Γ : Ctx n d} {a r : Ty n} {l : Locals n} {ns : Namespace} {rs : Table}

/-- Removing one application per typed binder recovers the original function. -/
theorem strip_feed (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows r)) :
    stripArgs (p.scope []).length (p.feed u f).erase = some f.erase :=
  Proofs.strip_feed p u f

/-- A name check on a branch examines its abstracted RHS and the rest of the matrix. -/
theorem row_iff {ls : List String} {C : Ctx n ls.length} {src rhs : Surface.Expr} {p rows}
    {f : Ref F n} {test hit rest : Linked F n ls.length} :
    Safe rs ns ls C (.cases (some src) ((p, rhs) :: rows)) (.app (.app (.app (.global f) test) hit) rest) ↔
      (∃ u, stripArgs (rowParams ns p ls).length hit = some u ∧ Safe rs ns ls C (curry (rowParams ns p ls) rhs).val u) ∧
      Safe rs ns ls C (.cases (some src) rows) rest :=
  Proofs.row_iff

variable {ls : List String} {C : Ctx n ls.length} (src : Surface.Expr)
    (D : Includes M Data.model) (lift : {b : Ty n} → Term F l.ctx b → Term F C b)
    (u : Term F C a) (fallback : Term F C r) {rows : List (Surface.Pattern × Surface.Expr)}
    {cs : List (Clause M l a r)}

/-- Given the binder counts, the test on the compiled term is exactly the test
on the scrutinee and all abstracted rows. It is independent of the fallback. -/
theorem compiled_iff
    (counts : List.Forall₂ (fun row c => (rowParams ns row.1 ls).length = (c.pat.scope []).length) rows cs) :
    Safe rs ns ls C (.cases (some src) rows) (Pattern.compileWith D lift u fallback cs).value.erase ↔
      (∃ xs, scrutinee? ls C src = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
      List.Forall₂ (fun row c => Safe rs ns ls C (curry (rowParams ns row.1 ls) row.2).val
        (lift (c.pat.close l c.body)).erase) rows cs :=
  Proofs.compiled_iff src D lift u fallback counts

/-- With the same lexical names, the lambda domains recover the actual types of all row binders. -/
theorem closed_binders (p : Pat M a) (b : Term F (p.scope l).ctx r) {pat : Surface.Pattern} {rhs : Surface.Expr}
    {z : Linked F n ls.length} (eq : ls.length = l.length)
    (code : HEq z (p.close l b).erase)
    (names : rowNames ns ls pat = (p.scope []).map Prod.fst)
    (safe : Safe rs ns ls C (curry (rowParams ns pat ls) rhs).val z) :
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 :=
  Proofs.closed_binders p b eq code names safe

open Pattern.Linker (SameScope)

/-- A guarded let applies its selectors without a conditional. The input
may be a list or the payload of a constructor with a proved hit. -/
theorem direct_binders (s : SameScope l ls C) {b body} (p : Pat M a)
    (x : Term F l.ctx a) (rhs : Term F (p.scope l).ctx r)
    (names : rowNames ns ls (Shape.localRow ns b).1 = (p.scope []).map Prod.fst)
    (pat : (bindingRhs b).all fun h => (ns.constructorAt [h.1.val]).isSome)
    (safe : Safe rs ns ls C (.letIn b body) (s.outward (p.feed x (p.close l rhs))).erase) :
    (∃ xs, scrutinee? ls C (Shape.localRow ns b).2 = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 :=
  Proofs.direct_binders s p x rhs names pat safe

/-- Coverage is immaterial to the spelling check. The last branch
can be any completion, including an unreachable one. -/
theorem input_rows (s : SameScope l ls C) (x : Term F l.ctx a) (z : Term F l.ctx r)
    (names : List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C (.cases (some src) rows) (s.outward (Pattern.compile D x z cs).value).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 :=
  Proofs.input_rows src D s x z names safe

/-- Neither currying nor shifting the body past the packed input
changes any of the binder domains recovered from the matrix. -/
theorem parameter_rows (s : SameScope l ls C) {node arity b}
    (h : Pattern.Linker.Parameters node arity rows)
    (cur : Term F l.ctx (.arr (.arr a r) b)) (z : Term F (l.ctx.push a) r)
    (names : List.Forall₂ (fun row c => rowNames ns ("" :: ls) row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C node (s.outward (.app cur (.lam (Pattern.compileWith D
      (fun y => Indreln.Binders.rename (Directives.Inline.shift l.ctx a) y) (.var 0) z cs).value))).erase) :
    ∀ c ∈ cs, ∀ x ∈ c.pat.scope [], Allowed rs x.2 x.1 :=
  Proofs.parameter_rows D s h cur z names safe

/-- Every typed pattern binding in a covered match passes the check, even in
unreachable arms. Lexical and typed names must agree in scope order. -/
theorem all_rows (s : SameScope l ls C) (x : Term F l.ctx a) (covers : Covers cs)
    (names : List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C (.cases (some src) rows) (s.outward (compileTotal D x cs covers)).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 :=
  input_rows src D s x _ names safe

end Silmaril.Logic.Lem.NameRestriction
