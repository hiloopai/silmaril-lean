module

public import Silmaril.Compiler.C.Flow.Defs

public section
namespace Silmaril.Proofs.Compiler.C.Flow

open Silmaril.Compiler.C.Flow

variable {Decl Expr State Value Stop Next : Type}
  {Decl' Expr' State' Value' Stop' Next' : Type}

theorem pure_agrees {state : State → State' → Prop} {stop : Stop → Stop' → Prop}
    {value : Value → Value' → Prop} {lhs : Value} {rhs : Value'} (related : value lhs rhs) :
    Step.Agrees state stop value (Step.pure lhs) (Step.pure rhs) :=
  fun {_ _} entries => ⟨related, entries⟩

theorem bind_agrees {state : State → State' → Prop} {stop : Stop → Stop' → Prop}
    {value : Value → Value' → Prop} {result : Next → Next' → Prop}
    {left : Step State Stop Value} {right : Step State' Stop' Value'}
    {next : Value → Step State Stop Next} {next' : Value' → Step State' Stop' Next'}
    (first : Step.Agrees state stop value left right)
    (rest : ∀ ⦃lhs rhs⦄, value lhs rhs → Step.Agrees state stop result (next lhs) (next' rhs)) :
    Step.Agrees state stop result (left.bind next) (right.bind next') := by
  intro src dst entries
  have related := first entries
  cases leftEq : left src with
  | error failure =>
    cases rightEq : right dst with
    | error failure' => simpa [leftEq, rightEq, ResultRel, Step.bind] using related
    | ok result => simp [leftEq, rightEq, ResultRel] at related
  | ok result =>
    obtain ⟨lhs, updated⟩ := result
    cases rightEq : right dst with
    | error failure => simp [leftEq, rightEq, ResultRel] at related
    | ok result =>
      obtain ⟨rhs, updated'⟩ := result
      rw [leftEq, rightEq] at related
      simpa [Step.bind, leftEq, rightEq] using (rest related.1 related.2)

theorem result_comp {MiddleState MiddleStop MiddleValue : Type}
    {state : State → MiddleState → Prop} {state' : MiddleState → State' → Prop}
    {stop : Stop → MiddleStop → Prop} {stop' : MiddleStop → Stop' → Prop}
    {value : Value → MiddleValue → Prop} {value' : MiddleValue → Value' → Prop}
    {left : Except Stop (Value × State)} {middle : Except MiddleStop (MiddleValue × MiddleState)}
    {right : Except Stop' (Value' × State')}
    (first : ResultRel state stop value left middle) (second : ResultRel state' stop' value' middle right) :
    ResultRel (Via state state') (Via stop stop') (Via value value') left right := by
  cases middle with
  | error failure =>
    cases left <;> cases right <;> simp only [ResultRel] at first second ⊢
    exact ⟨failure, first, second⟩
  | ok result =>
    obtain ⟨midValue, midState⟩ := result
    cases left <;> cases right <;> simp only [ResultRel] at first second ⊢
    rename_i leftResult rightResult
    obtain ⟨srcValue, srcState⟩ := leftResult
    obtain ⟨dstValue, dstState⟩ := rightResult
    exact ⟨⟨midValue, first.1, second.1⟩, ⟨midState, first.2, second.2⟩⟩

theorem toStmt_run (sem : Semantics Decl Expr State Value Stop)
    (body : Body Decl Expr) (entry : State) :
    body.toStmt.run sem entry = body.run sem entry := by
  simp only [Body.toStmt, Body.run, Stmt.run, Step.bind]
  cases body.decls.run sem entry <;> rfl

variable {left : Semantics Decl Expr State Value Stop}
  {right : Semantics Decl' Expr' State' Value' Stop'}
  {decl : Decl → Decl' → Prop} {expr : Expr → Expr' → Prop}
  {state : State → State' → Prop} {stop : Stop → Stop' → Prop} {value : Value → Value' → Prop}

theorem decls_agree (sem : Semantics.Agrees left right decl expr state stop value)
    {lhs : Decls Decl Expr} {rhs : Decls Decl' Expr'}
    (syntaxRel : Decls.Rel decl expr lhs rhs) :
    Step.Agrees state stop Eq (Decls.run left lhs) (Decls.run right rhs) := by
  induction syntaxRel with
  | nil => exact pure_agrees rfl
  | cons declRel exprRel _ tail =>
    exact bind_agrees (sem.eval exprRel) fun {_ _} vals =>
      bind_agrees (sem.initLocal declRel vals) fun {_ _} _ => tail

theorem stmt_agrees (sem : Semantics.Agrees left right decl expr state stop value)
    {lhs : Stmt Decl Expr} {rhs : Stmt Decl' Expr'}
    (syntaxRel : Stmt.Rel decl expr lhs rhs) :
    Step.Agrees state stop (Control.Rel value) (Stmt.run left lhs) (Stmt.run right rhs) := by
  induction syntaxRel with
  | skip => exact pure_agrees trivial
  | ret exprRel => exact bind_agrees (sem.eval exprRel) fun {_ _} vals => pure_agrees vals
  | declare declRel => exact bind_agrees (decls_agree sem declRel) fun {_ _} _ => pure_agrees trivial
  | branch exprRel _ _ yes no =>
    apply bind_agrees (sem.eval exprRel)
    intro lhs rhs vals
    apply bind_agrees (sem.truth vals)
    intro lhs rhs truth
    subst rhs
    cases lhs
    · exact no
    · exact yes
  | seq _ _ first rest =>
    apply bind_agrees first
    intro lhs rhs control
    cases lhs <;> cases rhs
    · exact rest
    · exact False.elim control
    · exact False.elim control
    · exact pure_agrees control

end Silmaril.Proofs.Compiler.C.Flow
