module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
public import Lean
public meta import Lean

/-! # Quote compiled safety certificates for the kernel

Clients of `lowerSpecCertified` run the parser, the resolver and the compiled
lowering at elaboration time, then quote the certificate's resolved input and
the compiled form as closed terms with `by_elab`. The kernel decides
`SpecInput.certifies` on the quoted terms and applies the general theorems.

The quoters cover exactly the forms the safety certificate admits:
names, calls with expression arguments, nullary `LET` with one definition,
natural-number literals, prime, prefix and infix operators, `[]`, `[A]_e`,
`WF_e(A)`, `SF_e(A)` and tuples in parsed bodies; flexible and rigid reads, literals, prime,
`\lnot`, `=`, `/=` and the Boolean connectives in compiled terms; data leaves,
`\lnot` and binary connectives in compiled predicates; and the form
`Init /\ [][Next]_e`. Anything else is an elaboration error, not a quotation. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Resolution DataElab

/-- The external signature of the quoted clients: no primitives. -/
def noPrimitives : ExternalSignature := fun _ => none

end Silmaril.Logic.Temporal.TLA.PassReference.Quote

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

/-- `noPrimitives` for compiled code: run the lowering at this signature, then
quote its output at `noPrimitives`. -/
def signature : ExternalSignature := fun _ => none

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for Resolution.BindingKind
deriving instance ToExpr for Resolution.Slot
deriving instance ToExpr for Resolution.Binding
deriving instance ToExpr for Resolution.ReferenceRole
deriving instance ToExpr for Resolution.Reference
deriving instance ToExpr for DataElab.Logic
deriving instance ToExpr for PassReference.Shape

def surface (name : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ name)) args

def emptyList (type : Lean.Name) : Lean.Expr :=
  mkApp (mkConst ``List.nil [0]) (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ type))

/-- Quote a parsed expression. Any form outside the certificate's shapes is an error. -/
partial def quoteSurface : Surface.Expr → TermElabM Lean.Expr
  | .ref (.operator (.ident spelling)) [] [] =>
    return surface `Expr.ref #[surface `RefHead.operator #[surface `OperatorName.ident #[toExpr spelling]],
      emptyList `OpArg, emptyList `Selector]
  | .ref (.operator (.ident spelling)) args@(_ :: _) [] => do
    let head := surface `RefHead.operator #[surface `OperatorName.ident #[toExpr spelling]]
    let args ← args.mapM fun
      | .expr actual => return surface `OpArg.expr #[← quoteSurface actual]
      | _ => throwError "call argument outside the certified shapes"
    let args ← Meta.mkListLit (mkConst ``Surface.OpArg) args
    return surface `Expr.ref #[head, args, emptyList `Selector]
  | .letIn [.definition (.operator .ordinary (.ident binder []) definition)] body => do
    let head := surface `OperatorHead.ident #[toExpr binder, emptyList `OperatorDecl]
    let declaration := surface `LetDecl.definition #[surface `Definition.operator
      #[surface `Visibility.ordinary #[], head, ← quoteSurface definition]]
    return surface `Expr.letIn #[← Meta.mkListLit (mkConst ``Surface.LetDecl) [declaration],
      ← quoteSurface body]
  | .literal (.natural value) =>
    return surface `Expr.literal #[surface `Literal.natural #[toExpr value]]
  | .postfix .prime operand =>
    return surface `Expr.postfix #[surface `PostfixOp.prime #[], ← quoteSurface operand]
  | .prefix .negation operand =>
    return surface `Expr.prefix #[surface `PrefixOp.negation #[], ← quoteSurface operand]
  | .prefix .always operand =>
    return surface `Expr.prefix #[surface `PrefixOp.always #[], ← quoteSurface operand]
  | .infix (.symbol spelling) left right =>
    return surface `Expr.infix #[surface `InfixOp.symbol #[toExpr spelling], ← quoteSurface left,
      ← quoteSurface right]
  | .action .square body subscript =>
    return surface `Expr.action #[surface `ActionBracket.square #[], ← quoteSurface body,
      ← quoteSurface subscript]
  | .fairness kind subscript action => do
    let kind := surface (match kind with | .weak => `Fairness.weak | .strong => `Fairness.strong) #[]
    return surface `Expr.fairness #[kind, ← quoteSurface subscript, ← quoteSurface action]
  | .tuple items => do
    let items ← items.mapM quoteSurface
    return surface `Expr.tuple #[← Meta.mkListLit (mkConst ``Surface.Expr) items]
  | .junction .conjunction items => do
    let items ← items.mapM quoteSurface
    return surface `Expr.junction #[surface `Junction.conjunction #[],
      ← Meta.mkListLit (mkConst ``Surface.Expr) items]
  | expr => throwError "parsed expression outside the certified shapes: {reprStr expr}"

def quoteInput (input : Input) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``Input.mk) #[toExpr input.home, ← quoteSurface input.body,
    toExpr input.references, toExpr input.bindings]

/-- Quote a certificate's resolved input: the `Spec` input, the `Init` and
`Next` identities, the subscript and the module's definitions. -/
def quoteSpecInput (input : SpecInput) : TermElabM Lean.Expr := do
  let entry := fun ((id, home, body) : BindingId × Site × Surface.Expr) => do
    let body ← quoteSurface body
    Meta.mkAppM ``Prod.mk #[toExpr id, ← Meta.mkAppM ``Prod.mk #[toExpr home, body]]
  let definitions ← input.definitions.mapM entry
  let type ← Meta.mkAppM ``Prod #[mkConst ``BindingId,
    ← Meta.mkAppM ``Prod #[mkConst ``Site, mkConst ``Surface.Expr]]
  return mkAppN (mkConst ``SpecInput.mk) #[← quoteInput input.spec, toExpr input.init, toExpr input.next,
    toExpr input.subscript, ← Meta.mkListLit type definitions]

/-- Apply a constructor at signature `noPrimitives` and the core fragment. -/
def node (ctor : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst ctor) (#[Lean.mkConst ``noPrimitives, Lean.mkConst ``Fragment.core] ++ args)

partial def quoteTerm : Term signature → TermElabM Lean.Expr
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .numeral value => return node ``Term.numeral #[toExpr value]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .not operand => return node ``Term.not #[← quoteTerm operand]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | term => throwError "compiled term outside the certified fragment: {reprStr term}"

def quoteScoped (e : DataElab.Temporal.ScopedExpr signature) : TermElabM Lean.Expr := do
  return node ``DataElab.Temporal.ScopedExpr.mk #[← quoteTerm e.term, toExpr e.slots,
    ← Meta.mkEqRefl (toExpr true)]

partial def quotePredicate : DataElab.Temporal.Predicate signature → TermElabM Lean.Expr
  | .data e => return node ``DataElab.Temporal.Predicate.data #[← quoteScoped e]
  | .neg p => return node ``DataElab.Temporal.Predicate.neg #[← quotePredicate p]
  | .binary op p q =>
    return node ``DataElab.Temporal.Predicate.binary #[toExpr op, ← quotePredicate p, ← quotePredicate q]
  | _ => throwError "compiled predicate outside the certified fragment"

/-- The type of quoted observation components. -/
def scopedType : Lean.Expr :=
  mkApp2 (mkConst ``DataElab.Temporal.ScopedExpr) (mkConst ``noPrimitives) (mkConst ``Fragment.core)

/-- Quote a compiled observation. -/
def quoteObservation (observation : DataElab.Temporal.Observation signature) : TermElabM Lean.Expr := do
  Meta.mkListLit scopedType (← observation.mapM quoteScoped)

/-- Quote a compiled `Init /\ [][Next]_e`. -/
def quoteForm : DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | .binary op (.state p) (.alwaysBracket q observation) => do
    return node ``DataElab.Temporal.Form.binary #[toExpr op,
      node ``DataElab.Temporal.Form.state #[← quotePredicate p],
      node ``DataElab.Temporal.Form.alwaysBracket #[← quotePredicate q, ← quoteObservation observation]]
  | _ => throwError "compiled form outside the certified shape"

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
