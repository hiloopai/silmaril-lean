module

public import Silmaril.Languages.Starlark.Functions.Lowering.Defs
public import Silmaril.Languages.Starlark.Resolve.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering.Resolve

/-- Normalized, unresolved input for the expression lowerer. The scalar
constructor accepts existing scalar trees, subject to the checks below. -/
inductive SourceExpr where
  | scalar (expression : Starlark.SourceExpr)
  | string (text : String)
  | bytes (payload : Array UInt8)
  | list (elements : List SourceExpr)
  | tuple (elements : List SourceExpr)
  | dict (entries : List (SourceExpr × SourceExpr))
  | index (receiver subscript : SourceExpr)
  | slice (receiver : SourceExpr) (start stop stride : Option SourceExpr)
  | call (callee : SourceExpr) (positional : List SourceExpr)
      (keywords : List (String × SourceExpr)) (star starStar : Option SourceExpr)
  | conditional (test yes no : SourceExpr)
  | logical (op : LogicalOp) (left right : SourceExpr)
  | compare (op : Lists.ComparisonOp) (left right : SourceExpr)
  | negate (operand : SourceExpr)
  | scalarOp (op : Lists.ScalarOp) (operands : List SourceExpr)

/-- Opt-ins for stock capabilities and explicitly supplied closed host operations.
The default supplies neither print nor any host operation. -/
structure Profile where
  set : Bool := false
  host : List Lists.HostBuiltin := []
  /-- Admit the native name `print`; the reached thread still needs an explicit trace. -/
  print : Bool := false
  /-- Admit code emission for plain field stores after separate AST intake. -/
  fieldStore : Bool := false
  deriving DecidableEq, Repr

/-- Names from the caller's already collected lexical scope. A nearer
captured binding can be supplied under the name and scope it has in this frame. -/
structure Context where
  locals : List String := []
  globals : List String := []
  profile : Profile := {}

inductive Error where
  | lexical (error : StaticError)
  | reservedName (name : String)
  | unsupportedUnary (op : UnaryOp)
  | unsupportedBinary (op : BinaryOp)
  deriving DecidableEq, Repr

abbrev Tracked := StateT (List Binding) (Except Error)

@[expose] def resolveReadValue (context : Context) (name : String) : Except Error (Expr × Option Binding) :=
  if name.toList.head? = some '$' then
    .error (.reservedName name)
  else
    match Starlark.resolveName context.locals context.globals name with
    | .ok (.bound binding) => .ok (.atom (.read (.bound binding)), some binding)
    | .ok (.predeclared value) => .ok (.atom (.read (.predeclared value)), none)
    | .error error =>
      match Lists.HostBuiltin.resolve context.profile.host name with
      | some id => .ok (.atom (.builtin (.host id)), none)
      | none =>
        match (if context.profile.set && name == "set" then some .set
          else if context.profile.print && name == "print" then some .print else Lists.Builtin.resolve name) with
        | some builtin => .ok (.atom (.builtin builtin), none)
        | none => .error (.lexical error)

@[expose] def resolveRead (context : Context) (name : String) : Tracked Expr := fun reads =>
  (resolveReadValue context name).map fun (value, slot) => (value, slot.elim reads (· :: reads))

@[expose] def resolveScalar (context : Context) : Starlark.SourceExpr → Tracked Expr
  | .int value => pure (.atom (.scalar (.int value)))
  | .float bits => pure (.atom (.scalar (.float bits)))
  | .read name => resolveRead context name
  | .unary op _ => throw (.unsupportedUnary op)
  | .binary op .. => throw (.unsupportedBinary op)
  | .logical op left right =>
    return .logical op (← resolveScalar context left) (← resolveScalar context right)
  | .conditional test yes no =>
    return .branch (← resolveScalar context test) (← resolveScalar context yes)
      (← resolveScalar context no)

/-- Thread the reversed read accumulator. Use `resolveTracked` for source-order reads. -/
@[expose] def resolveExpr (context : Context) : SourceExpr → Tracked Expr
  | .scalar expression => resolveScalar context expression
  | .string text => pure (.atom (.string text))
  | .bytes payload => pure (.atom (.bytes payload))
  | .list elements => do
    let resolved ← elements.attach.mapM fun element => do
      have := List.sizeOf_lt_of_mem element.property
      resolveExpr context element.val
    return .list resolved
  | .tuple elements => do
    let resolved ← elements.attach.mapM fun element => do
      have := List.sizeOf_lt_of_mem element.property
      resolveExpr context element.val
    return .tuple resolved
  | .dict entries => do
    let resolved ← entries.attach.mapM fun ⟨(key, value), member⟩ => do
      have := (entrySize member).1
      have := (entrySize member).2
      return (← resolveExpr context key, ← resolveExpr context value)
    return .dict resolved
  | .index receiver subscript =>
    return .index (← resolveExpr context receiver) (← resolveExpr context subscript)
  | .slice receiver start stop stride => do
    let receiver ← resolveExpr context receiver
    let start ← start.mapM (resolveExpr context)
    let stop ← stop.mapM (resolveExpr context)
    let stride ← stride.mapM (resolveExpr context)
    let omitted := Expr.atom (.scalar .none)
    return .slice receiver (start.getD omitted) (stop.getD omitted) (stride.getD omitted)
  | .call callee positional keywords star starStar => do
    let callee ← resolveExpr context callee
    let positional ← positional.attach.mapM fun ⟨expression, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      resolveExpr context expression
    let keywords ← keywords.attach.mapM fun ⟨(name, expression), member⟩ => do
      have := List.sizeOf_lt_of_mem member
      return (name, ← resolveExpr context expression)
    let star ← star.mapM (resolveExpr context)
    let starStar ← starStar.mapM (resolveExpr context)
    return .call callee positional keywords star starStar
  | .conditional test yes no =>
    return .branch (← resolveExpr context test) (← resolveExpr context yes) (← resolveExpr context no)
  | .logical op left right =>
    return .logical op (← resolveExpr context left) (← resolveExpr context right)
  | .compare op left right =>
    return .compare op (← resolveExpr context left) (← resolveExpr context right)
  | .negate operand =>
    return .branch (← resolveExpr context operand) (.atom (.scalar (.bool false))) (.atom (.scalar (.bool true)))
  | .scalarOp op operands => do
    let resolved ← operands.attach.mapM fun operand => do
      have := List.sizeOf_lt_of_mem operand.property
      resolveExpr context operand.val
    return .scalarOp op resolved
termination_by expression => sizeOf expression
decreasing_by all_goals (simp_all <;> omega)

theorem resolveExpr_scalarOp (context : Context) (op : Lists.ScalarOp) (operands : List SourceExpr) :
    resolveExpr context (.scalarOp op operands) = (do
      return .scalarOp op (← operands.mapM (resolveExpr context))) := by
  rw [resolveExpr]
  rw [List.mapM_subtype (g := resolveExpr context) (fun _ _ => rfl), List.unattach_attach]

/-- Resolve all operands and both branches, reporting lexical reads for closure
capture. Predeclared constants and built-ins have no slot to capture. -/
@[expose] def resolveTracked (context : Context) (expression : SourceExpr) : Except Error (Expr × List Binding) :=
  (resolveExpr context expression []).map fun (resolved, reads) => (resolved, reads.reverse)

/-- Resolve a normalized expression in an already collected lexical context.
The checked executor validates the explicit keyword names in the result. -/
def resolve (context : Context) (expression : SourceExpr) : Except Error Expr :=
  (resolveTracked context expression).map Prod.fst

end Silmaril.Languages.Starlark.Functions.Lowering.Resolve
