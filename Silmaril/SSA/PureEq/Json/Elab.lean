module

public import Silmaril.SSA.PureEq.Json.Defs
public meta import Silmaril.SSA.PureEq.Json.Defs
public meta import Lean.Elab.Term
public meta import Lean.Elab.Deriving.ToExpr

/-! # Reify an external pure SSA certificate as Lean data -/

namespace Silmaril.SSA.PureEq

open Lean

meta section

deriving instance ToExpr for Signature
deriving instance ToExpr for Node
deriving instance ToExpr for Reason
deriving instance ToExpr for Step
deriving instance ToExpr for Claim
deriving instance ToExpr for Certificate

/-- Read a local file relative to the client. Only certificate constructors,
strings, booleans and naturals are quoted. The elaborator returns no proof. -/
elab "pure_eq_json% " path:str : term => do
  let src := System.FilePath.mk (← readThe Core.Context).fileName
  let file := src.parent.getD "." / path.getString
  let h ← IO.FS.Handle.mk file .read
  let bytes ← h.read 65537
  let some text := String.fromUTF8? bytes | throwError "invalid UTF-8"
  match decode text with
  | .error msg => throwError "{msg}"
  | .ok doc => return toExpr doc.certificate

end

end Silmaril.SSA.PureEq
