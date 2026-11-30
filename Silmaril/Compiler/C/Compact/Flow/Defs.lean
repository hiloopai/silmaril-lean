module

public import Silmaril.Compiler.C.Compact.Defs
public import Silmaril.Compiler.C.Flow.Defs

@[expose] public section
namespace Silmaril.Compiler.C.Compact

open Silmaril.Compile.C.Sem

/-- Reuse the compact expression evaluator. Control flow is evaluated by
`Flow.Body.run`, independently of the existing `Compact.Body.run`. -/
def flowSemantics : Flow.Semantics Unit Expr (Array Int) Int C0.Stop where
  eval expr slots := (expr.eval (readSlot slots)).map (·, slots)
  initLocal _ value slots := .ok ((), slots.push value)
  truth value := Flow.Step.pure (value != 0)

def Body.toFlow : Body → Flow.Body Unit Expr
  | .ret value => ⟨[], .ret value⟩
  | .bind init next =>
    let rest := next.toFlow
    ⟨((), init) :: rest.decls, rest.code⟩
  | .branch test yes no => ⟨[], .branch test yes.toFlow.toStmt no.toFlow.toStmt⟩

/-- Observe a terminal body without exposing its private slots. Fallthrough
is distinguishable from return and from a stop. -/
def observeFlow (result : Except C0.Stop (Flow.Control Int × Array Int)) :
    Except C0.Stop (Option Int) :=
  result.map fun
    | (.next, _) => none
    | (.returned value, _) => some value

end Silmaril.Compiler.C.Compact
