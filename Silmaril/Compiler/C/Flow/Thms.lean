module

public import Silmaril.Compiler.C.Flow.Defs
import Silmaril.Proofs.Compiler.C.Flow

public section
namespace Silmaril.Compiler.C.Flow

variable {Decl Expr State Value Stop Next : Type}
  {Decl' Expr' State' Value' Stop' Next' : Type}

theorem Step.Agrees.bind {state : State → State' → Prop} {stop : Stop → Stop' → Prop}
    {value : Value → Value' → Prop} {result : Next → Next' → Prop}
    {left : Step State Stop Value} {right : Step State' Stop' Value'}
    {next : Value → Step State Stop Next} {next' : Value' → Step State' Stop' Next'}
    (first : Agrees state stop value left right)
    (rest : ∀ ⦃lhs rhs⦄, value lhs rhs → Agrees state stop result (next lhs) (next' rhs)) :
    Agrees state stop result (left.bind next) (right.bind next') :=
  Proofs.Compiler.C.Flow.bind_agrees first rest

theorem Step.Agrees.comp {MiddleState MiddleStop MiddleValue : Type}
    {state : State → MiddleState → Prop} {state' : MiddleState → State' → Prop}
    {stop : Stop → MiddleStop → Prop} {stop' : MiddleStop → Stop' → Prop}
    {value : Value → MiddleValue → Prop} {value' : MiddleValue → Value' → Prop}
    {left : Step State Stop Value} {middle : Step MiddleState MiddleStop MiddleValue}
    {right : Step State' Stop' Value'}
    (first : Agrees state stop value left middle) (second : Agrees state' stop' value' middle right) :
    Agrees (Via state state') (Via stop stop') (Via value value') left right := by
  rintro src dst ⟨_, entries, entries'⟩
  exact Proofs.Compiler.C.Flow.result_comp (first entries) (second entries')

theorem Body.toStmt_run (sem : Semantics Decl Expr State Value Stop)
    (body : Body Decl Expr) (entry : State) :
    body.toStmt.run sem entry = body.run sem entry :=
  Proofs.Compiler.C.Flow.toStmt_run sem body entry

variable {left : Semantics Decl Expr State Value Stop}
  {right : Semantics Decl' Expr' State' Value' Stop'}
  {decl : Decl → Decl' → Prop} {expr : Expr → Expr' → Prop}
  {state : State → State' → Prop} {stop : Stop → Stop' → Prop} {value : Value → Value' → Prop}

theorem Decls.Rel.run {lhs : Decls Decl Expr} {rhs : Decls Decl' Expr'} (syntaxRel : Rel decl expr lhs rhs)
    (sem : Semantics.Agrees left right decl expr state stop value) :
    Step.Agrees state stop Eq (Decls.run left lhs) (Decls.run right rhs) :=
  Proofs.Compiler.C.Flow.decls_agree sem syntaxRel

theorem Stmt.Rel.run {lhs : Stmt Decl Expr} {rhs : Stmt Decl' Expr'} (syntaxRel : Rel decl expr lhs rhs)
    (sem : Semantics.Agrees left right decl expr state stop value) :
    Step.Agrees state stop (Control.Rel value) (Stmt.run left lhs) (Stmt.run right rhs) :=
  Proofs.Compiler.C.Flow.stmt_agrees sem syntaxRel

theorem Body.run_agrees {lhs : Body Decl Expr} {rhs : Body Decl' Expr'}
    (decls : Decls.Rel decl expr lhs.decls rhs.decls) (code : Stmt.Rel decl expr lhs.code rhs.code)
    (sem : Semantics.Agrees left right decl expr state stop value) :
    Step.Agrees state stop (Control.Rel value) (lhs.run left) (rhs.run right) :=
  (decls.run sem).bind fun {_ _} _ => code.run sem

end Silmaril.Compiler.C.Flow
