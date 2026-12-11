module

public meta import Lean
public meta import Veir.Input
public import Length.Fixture
public meta import Length.Fixture

/-! Quote typed data read from VeIR. The elaborator builds a literal
`Image`, never a proof. Unsupported fields fail closed. -/

namespace GhidraReplay.Length
open Veir

meta section
open Lean Lean.Elab Lean.Elab.Term

deriving instance ToExpr for OperationPtr
deriving instance ToExpr for RegionPtr
deriving instance ToExpr for BlockPtr
deriving instance ToExpr for OpResultPtr
deriving instance ToExpr for BlockArgumentPtr
deriving instance ToExpr for ValuePtr
deriving instance ToExpr for IntegerType.Signedness
deriving instance ToExpr for IntegerType
deriving instance ToExpr for IntegerAttr
deriving instance ToExpr for IndexAttr
deriving instance ToExpr for ArithConstantProperties
deriving instance ToExpr for ArithIntegerOverflowFlagsAttr
deriving instance ToExpr for ArithIntegerOverflowFlagsProperties
deriving instance ToExpr for DisjointProperties
deriving instance ToExpr for ExactProperties
deriving instance ToExpr for NnegProperties
deriving instance ToExpr for Data.LLVM.IntPred
deriving instance ToExpr for IcmpProperties
deriving instance ToExpr for DenseArrayAttr
deriving instance ToExpr for CondBrProperties
deriving instance ToExpr for Arith
deriving instance ToExpr for Cf
deriving instance ToExpr for Func

private def dictionary (d : DictionaryAttr) : TermElabM Expr := do
  unless d.entries.isEmpty do throwError "unexpected operation attributes"
  return mkConst ``DictionaryAttr.empty

private def types (ts : Array TypeAttr) : TermElabM Expr := do
  let es ← ts.toList.mapM fun ty => do
    let .integerType ⟨w, .signless⟩ := ty.val | throwError "expected signless integer"
    pure (mkApp (mkConst ``intTy) (toExpr w))
  Meta.mkArrayLit (mkConst ``TypeAttr) es

private def signature (ts : Array Veir.Attribute) : TermElabM Expr := do
  let es ← ts.toList.mapM fun t => do
    let .integerType i := t | throwError "expected integer in function signature"
    pure (mkApp (mkConst ``Veir.Attribute.integerType) (toExpr i))
  Meta.mkArrayLit (mkConst ``Veir.Attribute) es

private def functionProps (p : FuncFuncProperties) : TermElabM Expr := do
  let name := mkApp (mkConst ``StringAttr.mk)
    (mkApp (mkConst ``ByteArray.mk) (toExpr p.sym_name.value.data))
  let t := p.function_type
  let ty := mkApp3 (mkConst ``FunctionType.mk)
    (← signature t.inputs) (← signature t.outputs) (toExpr t.isVarArg)
  return mkApp3 (mkConst ``FuncFuncProperties.mk) name ty (← dictionary p.extra)

private def arithProps (op : Arith) (p : op.propertiesOf) : TermElabM Expr :=
  match op with
  | .constant => pure (toExpr (α := ArithConstantProperties) p)
  | .cmpi => pure (toExpr (α := IcmpProperties) p)
  | .addi | .muli | .subi | .trunci => pure (toExpr (α := ArithIntegerOverflowFlagsProperties) p)
  | .ori => pure (toExpr (α := DisjointProperties) p)
  | .shrui => pure (toExpr (α := ExactProperties) p)
  | .extui => pure (toExpr (α := NnegProperties) p)
  | .andi | .xori | .select => pure (toExpr (α := Unit) p)
  | _ => throwError "unsupported arithmetic operation"

private def quoteKind (k : OpKind OpCode) : TermElabM Expr := do
  let mk (dialect : Name) (op props : Expr) :=
    mkApp2 (mkConst ``kind) (mkApp (mkConst dialect) op) props
  match k with
  | ⟨.arith op, p⟩ => return mk ``OpCode.arith (toExpr op) (← arithProps op p)
  | ⟨.cf .br, p⟩ => return mk ``OpCode.cf (toExpr Cf.br) (toExpr (α := Unit) p)
  | ⟨.cf .cond_br, p⟩ => return mk ``OpCode.cf (toExpr Cf.cond_br) (toExpr (α := CondBrProperties) p)
  | ⟨.func .return, p⟩ => return mk ``OpCode.func (toExpr Func.return) (toExpr (α := Unit) p)
  | ⟨.func .func, p⟩ => return mk ``OpCode.func (toExpr Func.func) (← functionProps p)
  | ⟨.llvm .intr__ctpop, p⟩ => return mk ``OpCode.llvm (mkConst ``Llvm.intr__ctpop) (toExpr (α := Unit) p)
  | _ => throwError "unsupported operation"

private def opt (ty : Name) (f : α → TermElabM Expr) (x : Option α) : TermElabM Expr := do
  match x with
  | none => return mkApp (mkConst ``Option.none [.zero]) (mkConst ty)
  | some v => return mkApp2 (mkConst ``Option.some [.zero]) (mkConst ty) (← f v)

private def entries (ty : Name) (f : α → TermElabM Expr) (xs : List (Option α)) :
    TermElabM Expr := do
  Meta.mkListLit (mkApp (mkConst ``Option [.zero]) (mkConst ty)) (← xs.mapM (opt ty f))

private def quoteOp (o : OpView) : TermElabM Expr := do
  return mkApp8 (mkConst ``OpView.mk) (toExpr o.ptr) (← quoteKind o.kind) (← types o.types)
    (toExpr o.operands) (toExpr o.targets) (toExpr o.next) (toExpr o.regions) (← dictionary o.attrs)

private def quoteBlock (b : BlockView) : TermElabM Expr := do
  return mkApp5 (mkConst ``BlockView.mk) (toExpr b.ptr) (← types b.types)
    (toExpr b.firstOp) (toExpr b.next) (← entries ``OpView quoteOp b.ops)

elab "parse_length% " path:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := (dir / path.getString).toString
  let (ctx, fn, _) ← IO.ofExcept (← (Veir.Input.parseSourceFile (some file)
    (allowUnregisteredDialect := false) (verifyAfterParse := true)).run)
  let g := inspect ctx.raw fn
  return mkApp4 (mkConst ``Image.mk) (← opt ``OpView quoteOp g.fn)
    (toExpr g.body) (toExpr g.entry) (← entries ``BlockView quoteBlock g.blocks)

end
end GhidraReplay.Length
