module

import Silmaril.Compiler.C.Compact.Codec
import Silmaril.Compiler.C.Compact.Flow.Thms
meta import Silmaril.Compiler.C.Compact.Codec
meta import Silmaril.Compiler.C.Compact.Flow.Defs

namespace Silmaril.Compiler.C.Compact

open Silmaril.Compiler.C

private def decodedExample := "(compact-c-i32-v1 1 (let (add (slot 0) (lit 1)) (if (gt (slot 1) (lit 2)) (return (slot 1)) (return (lit 0)))))"

private def runDecoded (slots : Array Int) : Option Int := do
  let fn ← (Function.decode decodedExample).toOption
  match observeFlow (fn.body.toFlow.run flowSemantics slots) with
  | .ok returned => returned
  | .error _ => none

#guard runDecoded #[2] == some 3
#guard runDecoded #[0] == some 0

private def overflow : Bool :=
  let body : Body := .bind (.bin .add (.slot 0) (.literal 1)) (.ret (.slot 1))
  match body.toFlow.run flowSemantics #[2147483647] with
  | .error (.undefined reason) => reason == "signed integer overflow"
  | _ => false

example : overflow = true := by decide

private def flowExample : Flow.Body Unit Expr :=
  ⟨[((), .literal 7), ((), .slot 0)],
    .seq .skip (.seq (.ret (.slot 1)) (.declare [((), .slot 99)]))⟩

example : (flowExample.run flowSemantics #[]).toOption.map Prod.fst = some (.returned 7) := by decide

example : ((Flow.Stmt.skip : Flow.Stmt Unit Expr).run flowSemantics #[]).toOption.map Prod.fst =
    some .next := by decide

end Silmaril.Compiler.C.Compact
