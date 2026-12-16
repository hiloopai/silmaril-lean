module

public import Silmaril.SSA.LLVMText.Parser
public meta import Silmaril.SSA.LLVMText.Parser
public meta import Lean.Elab.Term
meta import Lean.Elab.Deriving.ToExpr

/-! Literal-only quotation. Reify constructors and prove the two obligations
afresh. LLVM names remain strings and never become Lean identifiers. -/

meta section

namespace Silmaril.SSA.LLVMText

open Lean

deriving instance ToExpr for SQLite.LLVMLifting.Alignment
deriving instance ToExpr for GEP
deriving instance ToExpr for Spill
deriving instance ToExpr for Getter

/-- Quote one projected Clang getter, for example `llvm% r#"…"#`.
Only a string literal is accepted. -/
elab "llvm% " source:str : term => do
  let s := source.getString
  match parse s with
  | .error msg => throwErrorAt source "LLVM getter: {msg}"
  | .ok checked =>
    let g := toExpr checked.ir
    let spelling ← Meta.mkEq (mkApp (mkConst ``lex) (toExpr s))
      (mkApp (mkConst ``Getter.tokens) g)
    let wf := mkApp (mkConst ``Getter.WellFormed) g
    return mkApp4 (mkConst ``Checked.mk) (toExpr s) g
      (← Meta.mkDecideProof spelling) (← Meta.mkDecideProof wf)

end Silmaril.SSA.LLVMText
