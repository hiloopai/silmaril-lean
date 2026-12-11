module

public import Silmaril.Logic.Lem.Elaboration.Code.Annotations

/-! # Foreign syntax in Lem term representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement
open Elaboration

namespace Quotation

mutual
def ty : Surface.TypeNode → Bool
  | .backend .. => true
  | .wild | .var _ | .length _ => false
  | .app _ ts | .tuple ts => types ts
  | .arrow ⟨_, a⟩ ⟨_, b⟩ => ty a || ty b
  | .paren ⟨_, a⟩ => ty a

def types : List Surface.Ty → Bool
  | [] => false
  | ⟨_, t⟩ :: ts => ty t || types ts
end

mutual
/-- Even an empty backend token counts. Literal strings are Lem values. -/
def term : Surface.ExprNode → Bool
  | .backend _ => true
  | .ident _ | .lengthVar _ | .lit _ => false
  | .typed e _ | .paren e | .block e | .field e _ | .access e .. | .lambda _ e => expr e
  | .app a b | .binop a _ b | .cons a b | .letIn ⟨_, _, a⟩ b => expr a || expr b
  | .ite c a b => expr c || expr a || expr b
  | .tuple es | .list es | .set es | .vector es => terms es
  | .record base fs => optional base || fields fs
  | .cases scrut rows => optional scrut || arms rows
  | .doBlock _ binds e => arms binds || expr e
  | .quant _ bs e => binders bs || expr e
  | .comprehension _ e bs p => expr e || binders bs || expr p

def expr : Surface.Expr → Bool
  | ⟨_, e⟩ => term e

def terms : List Surface.Expr → Bool
  | [] => false
  | e :: es => expr e || terms es

def optional : Option Surface.Expr → Bool
  | none => false
  | some e => expr e

def fields : List (Surface.Path × Surface.Expr) → Bool
  | [] => false
  | (_, e) :: fs => expr e || fields fs

def arms : List (Surface.Pattern × Surface.Expr) → Bool
  | [] => false
  | (_, e) :: rows => expr e || arms rows

def binders : List (Surface.Binder Surface.Expr) → Bool
  | [] => false
  | .name _ :: bs => binders bs
  | .set _ e :: bs | .list _ e :: bs => expr e || binders bs
end

end Quotation

/-- Include annotations on patterns, local bindings and nested expressions. -/
def quoted (e : Surface.Expr) : Bool :=
  Quotation.expr e || Quotation.types (Annotation.Source.expr e)

end Silmaril.Logic.Lem.Directives.Inactive.Replacement
