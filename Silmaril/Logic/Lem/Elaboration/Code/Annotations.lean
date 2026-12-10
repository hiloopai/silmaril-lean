module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs

/-! # Ordinary type parameters of an unsigned definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

namespace Annotation

mutual

/-- Numeric variables are a separate kind of parameter. -/
def ty : Surface.TypeNode → List String
  | .var x => [x]
  | .wild | .length _ => []
  | .paren ⟨_, a⟩ => ty a
  | .arrow ⟨_, a⟩ ⟨_, b⟩ => ty a ++ ty b
  | .app _ ts | .backend _ ts | .tuple ts => types ts

def types : List Surface.Ty → List String
  | [] => []
  | ⟨_, t⟩ :: ts => ty t ++ types ts

end

mutual

def pattern : Surface.PatternNode → List String
  | .wild | .add .. | .lit _ => []
  | .alias ⟨_, p⟩ _ | .paren ⟨_, p⟩ => pattern p
  | .typed ⟨_, p⟩ t => pattern p ++ ty t.val
  | .cons ⟨_, p⟩ ⟨_, q⟩ => pattern p ++ pattern q
  | .app _ ps | .vector ps | .vectorConcat ps | .tuple ps | .list ps => patterns ps
  | .record fs => patternFields fs

def patterns : List Surface.Pattern → List String
  | [] => []
  | ⟨_, p⟩ :: ps => pattern p ++ patterns ps

def patternFields : List (Surface.Path × Surface.Pattern) → List String
  | [] => []
  | (_, ⟨_, p⟩) :: fs => pattern p ++ patternFields fs

end

def head : Surface.BindingHead → List String
  | .value p => pattern p.val
  | .function _ ps => patterns ps

mutual

/-- Scan the original syntax, including child nodes owned by hooks. Value
binders introduce no new type-variable scope inside a definition. The
mutual structural recursion also computes during kernel reduction. -/
def node : Surface.ExprNode → List String
  | .ident _ | .backend _ | .lengthVar _ | .lit _ => []
  | .paren e | .block e | .field e _ | .access e .. => expr e
  | .typed e t => expr e ++ ty t.val
  | .app a b | .binop a _ b | .cons a b => expr a ++ expr b
  | .ite a b c => expr a ++ expr b ++ expr c
  | .tuple es | .list es | .set es | .vector es => exprs es
  | .lambda ps e => patterns ps ++ expr e
  | .letIn ⟨h, t, rhs⟩ e => head h ++ types t.toList ++ expr rhs ++ expr e
  | .record base fs => optionalExpr base ++ fields fs
  | .cases scrut rows => optionalExpr scrut ++ arms rows
  | .doBlock _ binds e => arms binds ++ expr e
  | .quant _ bs e => binders bs ++ expr e
  | .comprehension _ e bs pred => expr e ++ binders bs ++ expr pred

def expr : Surface.Expr → List String
  | ⟨_, e⟩ => node e

def exprs : List Surface.Expr → List String
  | [] => []
  | e :: es => expr e ++ exprs es

def optionalExpr : Option Surface.Expr → List String
  | none => []
  | some e => expr e

def fields : List (Surface.Path × Surface.Expr) → List String
  | [] => []
  | (_, e) :: fs => expr e ++ fields fs

def arms : List (Surface.Pattern × Surface.Expr) → List String
  | [] => []
  | (p, e) :: rows => pattern p.val ++ expr e ++ arms rows

def binders : List (Surface.Binder Surface.Expr) → List String
  | [] => []
  | .name _ :: bs => binders bs
  | .set p e :: bs | .list p e :: bs => pattern p.val ++ expr e ++ binders bs

end

end Annotation

/-- Allocate a single rigid parameter per distinct annotation variable. -/
def annotationParams (e : Surface.ExprNode) : List String := (Annotation.node e).eraseDups

/-- Every quantified name comes from this body and every slot occurs
in the exported type. Lowering at this exact signature is required separately. -/
def Annotated (e : Surface.ExprNode) (sig : Signature) : Prop :=
  sig.params = annotationParams e ∧ sig.params.Nodup ∧
    ∀ i : Fin sig.scheme.arity, i.val ∈ (Inference.instantiate (n := 0) sig.scheme 0).vars

end Silmaril.Logic.Lem.Elaboration
