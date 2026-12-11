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

/- Keep every annotation for checking in the declaration scope. -/
namespace Source

mutual

def pattern : Surface.PatternNode → List Surface.Ty
  | .wild | .add .. | .lit _ => []
  | .alias ⟨_, p⟩ _ | .paren ⟨_, p⟩ => pattern p
  | .typed ⟨_, .app ⟨_, []⟩ []⟩ ⟨_, .wild⟩ => []
  | .typed ⟨_, p⟩ t => pattern p ++ [t]
  | .cons ⟨_, p⟩ ⟨_, q⟩ => pattern p ++ pattern q
  | .app _ ps | .vector ps | .vectorConcat ps | .tuple ps | .list ps => patterns ps
  | .record fs => patternFields fs

def patterns : List Surface.Pattern → List Surface.Ty
  | [] => []
  | ⟨_, p⟩ :: ps => pattern p ++ patterns ps

def patternFields : List (Surface.Path × Surface.Pattern) → List Surface.Ty
  | [] => []
  | (_, ⟨_, p⟩) :: fs => pattern p ++ patternFields fs

end

def head : Surface.BindingHead → List Surface.Ty
  | .value p => pattern p.val
  | .function _ ps => patterns ps

mutual

/-- Scan the original syntax, including child nodes owned by hooks. Value
binders introduce no new type-variable scope inside a definition. The
mutual structural recursion also computes during kernel reduction. -/
def node : Surface.ExprNode → List Surface.Ty
  | .ident _ | .backend _ | .lengthVar _ | .lit _ => []
  | .paren e | .block e | .field e _ | .access e .. => expr e
  | .typed e t => expr e ++ [t]
  | .app a b | .binop a _ b | .cons a b => expr a ++ expr b
  | .ite a b c => expr a ++ expr b ++ expr c
  | .tuple es | .list es | .set es | .vector es => exprs es
  | .lambda ps e => patterns ps ++ expr e
  | .letIn ⟨h, t, rhs⟩ e => head h ++ t.toList ++ expr rhs ++ expr e
  | .record base fs => optionalExpr base ++ fields fs
  | .cases scrut rows => optionalExpr scrut ++ arms rows
  | .doBlock _ binds e => arms binds ++ expr e
  | .quant _ bs e => binders bs ++ expr e
  | .comprehension _ e bs pred => expr e ++ binders bs ++ expr pred

def expr : Surface.Expr → List Surface.Ty
  | ⟨_, e⟩ => node e

def exprs : List Surface.Expr → List Surface.Ty
  | [] => []
  | e :: es => expr e ++ exprs es

def optionalExpr : Option Surface.Expr → List Surface.Ty
  | none => []
  | some e => expr e

def fields : List (Surface.Path × Surface.Expr) → List Surface.Ty
  | [] => []
  | (_, e) :: fs => expr e ++ fields fs

def arms : List (Surface.Pattern × Surface.Expr) → List Surface.Ty
  | [] => []
  | (p, e) :: rows => pattern p.val ++ expr e ++ arms rows

def binders : List (Surface.Binder Surface.Expr) → List Surface.Ty
  | [] => []
  | .name _ :: bs => binders bs
  | .set p e :: bs | .list p e :: bs => pattern p.val ++ expr e ++ binders bs

end

end Source

def pattern p := types (Source.pattern p)
def patterns ps := types (Source.patterns ps)
def patternFields fs := types (Source.patternFields fs)
def head h := types (Source.head h)
def node e := types (Source.node e)
def expr e := types (Source.expr e)
def exprs es := types (Source.exprs es)
def optionalExpr e := types (Source.optionalExpr e)
def fields fs := types (Source.fields fs)
def arms rows := types (Source.arms rows)
def binders bs := types (Source.binders bs)

/-- Recover the formal parameters and body of a definition. Stop at
ascriptions so their original types and grouping take precedence. -/
def formals : Surface.ExprNode → List Surface.Pattern × Surface.ExprNode
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => formals e
  | .lambda ps ⟨_, e⟩ =>
    let (qs, body) := formals e
    (ps ++ qs, body)
  | e => ([], e)

/-- Parentheses and aliases do not hide an ascription on a whole formal. -/
def ascribed : Surface.PatternNode → Bool
  | .typed ⟨_, .app ⟨_, []⟩ []⟩ ⟨_, .wild⟩ => false
  | .typed .. => true
  | .paren ⟨_, p⟩ | .alias ⟨_, p⟩ _ => ascribed p
  | _ => false

/-- A result annotation on a function sits inside its lambdas. The match
still supplies the constraints, including the written result type. -/
def matchBody : Surface.ExprNode → Bool
  | .cases .. => true
  | .typed ⟨_, e⟩ _ | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => matchBody e
  | _ => false

/-- A local function may bind wildcard or structured arguments. A
simple value binding does not open this generalization path. -/
def patternedLocal : Surface.BindingHead → Bool
  | .function _ ps => ps.any fun p => (simple p).isNone
  | .value _ => false

/-- In addition to matches, consider a local function at the head
of a definition with no outer formals. Its initializer and continuation
must be solved together at one type before global generalization. -/
def patternBody (ps : List Surface.Pattern) (body : Surface.ExprNode) : Bool :=
  match body with
  | .letIn b _ => ps.isEmpty && patternedLocal b.head
  | _ => matchBody body

/-- Ground annotations in pattern expressions, do blocks and
quantifiers can leave parameters free. Elsewhere require all
annotations to belong to formals. -/
def bindingHead (e : Surface.ExprNode) : Bool :=
  let (ps, body) := formals e
  (body matches .doBlock .. | .quant ..) || patternBody ps body ||
    (ps.any (fun p => !ascribed p.val) && !(Source.patterns ps).isEmpty && (Source.node body).isEmpty)

/-- All written types must form in the original namespace with *both*
parameter contexts empty. In particular, `TypeArgs.size` requires
`LengthOf []`, even under an alias that erases its length. -/
def GroundBinding (ns : Namespace) (e : Surface.ExprNode) : Prop :=
  bindingHead e ∧ ∀ i : Fin (Source.node e).length, ∃ a, TypeIn ns [] ((Source.node e).get i).val a

def Proposable (ns : Namespace) (e : Surface.ExprNode) (s : Core.Scheme) : Prop :=
  Source.node e = [] ∨ (GroundBinding ns e ∧ TupleShape.clear s.body)

end Annotation

/-- Allocate a single rigid parameter per distinct annotation variable. -/
def annotationParams (e : Surface.ExprNode) : List String := (Annotation.node e).eraseDups

/-- Every quantified name comes from this body and every slot occurs
in the exported type. Lowering at this exact signature is required separately. -/
def Annotated (e : Surface.ExprNode) (sig : Signature) : Prop :=
  sig.params = annotationParams e ∧ sig.UsesParams

end Silmaril.Logic.Lem.Elaboration
