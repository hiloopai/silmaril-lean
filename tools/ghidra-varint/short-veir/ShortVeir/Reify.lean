module

public meta import Lean
public meta import Veir.Input
public import ShortVeir.Shape
public meta import ShortVeir.Shape

/-! Quote typed data read from VeIR. The elaborator builds a literal
`Graph`, never a proof. Unsupported fields fail closed. -/

namespace ShortVeir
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
    match ty.val with
    | .integerType ⟨w, .signless⟩ => pure (mkApp (mkConst ``intTy) (toExpr w))
    | .llvmPointerType p => pure (mkApp (mkConst ``ptrTy) (toExpr p.addressSpace))
    | _ => throwError "unexpected type"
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
  | .addi | .muli | .subi | .shli | .trunci => pure (toExpr (α := ArithIntegerOverflowFlagsProperties) p)
  | .ori => pure (toExpr (α := DisjointProperties) p)
  | .shrui => pure (toExpr (α := ExactProperties) p)
  | .extui => pure (toExpr (α := NnegProperties) p)
  | .andi | .extsi | .xori | .select => pure (toExpr (α := Unit) p)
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
  | ⟨.llvm .inttoptr, p⟩ => return mk ``OpCode.llvm (mkConst ``Llvm.inttoptr) (toExpr (α := Unit) p)
  | ⟨.llvm .load, p⟩ =>
    unless p = loadProps do throwError "unexpected load properties"
    return mk ``OpCode.llvm (mkConst ``Llvm.load) (mkConst ``loadProps)
  | ⟨.llvm .store, p⟩ =>
    unless p = storeProps do throwError "unexpected store properties"
    return mk ``OpCode.llvm (mkConst ``Llvm.store) (mkConst ``storeProps)
  | _ => throwError "unsupported operation"

private def quoteOp (o : OpView) : TermElabM Expr := do
  return mkApp8 (mkConst ``OpView.mk) (toExpr o.ptr) (← quoteKind o.kind) (← types o.types)
    (toExpr o.operands) (toExpr o.targets) (toExpr o.next) (toExpr o.regions) (← dictionary o.attrs)

private def quoteBlock (c : IRContext OpCode) (b : BlockPtr) : TermElabM Expr := do
  let mut p := b.getFirstOp! c
  let mut ops := #[]
  for _ in [:c.operations.size] do
    let some o := p | break
    let some view := readOp c o | throwError "invalid op"
    ops := ops.push (← quoteOp view)
    p := view.next
  unless p.isNone do throwError "unterminated operation list"
  return mkApp5 (mkConst ``ShortVeir.Block.mk) (toExpr b) (← types (b.getArgumentTypes! c))
    (toExpr (b.getFirstOp! c)) (toExpr (b.getNextBlock! c))
    (← Meta.mkListLit (mkConst ``OpView) ops.toList)

/- Reify one edited operation for a closed negative control. -/
elab "parse_row% " path:str ptr:num : term => do
  let (ctx, _, _) ← IO.ofExcept (← (Veir.Input.parseSourceFile (some path.getString)
    (allowUnregisteredDialect := false) (verifyAfterParse := true)).run)
  let some op := readOp ctx.raw ⟨ptr.getNat⟩ | throwError "invalid test operation"
  quoteOp op

elab "parse_codec% " path:str : term => do
  let (ctx, fn, _) ← IO.ofExcept (← (Veir.Input.parseSourceFile (some path.getString)
    (allowUnregisteredDialect := false) (verifyAfterParse := true)).run)
  let c := ctx.raw
  let some f := readOp c fn | throwError "invalid function"
  let region := fn.getRegion! c 0
  let some entry := region.getFirstBlock! c | throwError "no entry"
  let mut p := some entry
  let mut blocks := #[]
  for _ in [:c.blocks.size] do
    let some b := p | break
    blocks := blocks.push (← quoteBlock c b)
    p := b.getNextBlock! c
  unless p.isNone do throwError "unterminated block list"
  return mkApp4 (mkConst ``Graph.mk) (← quoteOp f) (toExpr region) (toExpr entry)
    (← Meta.mkListLit (mkConst ``ShortVeir.Block) blocks.toList)

end
end ShortVeir
