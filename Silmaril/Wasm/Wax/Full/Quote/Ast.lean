module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public meta import Silmaril.Wasm.Wax.Full.Syntax.Defs
public meta import Lean.Elab.Deriving.ToExpr
public meta import Lean.ToExpr

/-! Reify the parser's own tree, including its locations, attributes and hints. -/

meta section

namespace Silmaril.Wasm.Wax.Full.Quote

open Lean

deriving instance ToExpr for Loc
deriving instance ToExpr for Located
deriving instance ToExpr for HeapType
deriving instance ToExpr for RefType
deriving instance ToExpr for ValType
deriving instance ToExpr for FuncType
deriving instance ToExpr for PackedType
deriving instance ToExpr for StorageType
deriving instance ToExpr for FieldType
deriving instance ToExpr for CompType
deriving instance ToExpr for SubType
deriving instance ToExpr for AddrType
deriving instance ToExpr for CmpOp
deriving instance ToExpr for Cond
deriving instance ToExpr for Hint
deriving instance ToExpr for Hints
deriving instance ToExpr for Signage
deriving instance ToExpr for UnOp
deriving instance ToExpr for BinOp
deriving instance ToExpr for NumType
deriving instance ToExpr for CastType
deriving instance ToExpr for Catch
deriving instance ToExpr for OnClause
deriving instance ToExpr for MatchPattern
deriving instance ToExpr for InstrDesc, Instr, TryCatchArm
deriving instance ToExpr for Attribute
deriving instance ToExpr for ImportKind
deriving instance ToExpr for ImportDecl
deriving instance ToExpr for V128Shape
deriving instance ToExpr for V128
deriving instance ToExpr for DataElem
deriving instance ToExpr for MemData
deriving instance ToExpr for DataMode
deriving instance ToExpr for ElemMode
deriving instance ToExpr for ModuleField

/-- Produce a closed constructor term for the complete located source module. -/
public def quoteAst (m : Module Loc) : Lean.Expr := toExpr m

end Silmaril.Wasm.Wax.Full.Quote
