module

import Silmaril.Compiler.C.Compact.Template.Thms
import Silmaril.Compiler.C.Compact.Template.Examples
meta import Silmaril.Compiler.C.Compact.Template.Examples

namespace Silmaril.Compiler.C.Compact.Template

open Silmaril.Compiler.C

private def fixture : String := include_str "../../examples/compiles-to/compact-template/doubling.sexp"

private def errorMessage {α : Type} : Except String α → Option String
  | .error message => some message
  | .ok _ => none

private def result (program : Program) (filling : Filling) (entry : Entry) :
    Option (Flow.Control Int × Entry) := do
  (← (program.inspect filling entry).toOption).toOption

#guard doubling.encode == fixture
#guard decide ((Program.decode fixture).toOption = some doubling)
#guard (Program.decode fixture).toOption.map Program.encode == some fixture

#guard decide (result doubling copyArgument #[20] = some (.returned 40, #[20, 40]))
#guard decide (result doubling testArgument #[20] = some (.returned 2, #[20, 2]))
#guard decide (result doubling testArgument #[0] = some (.returned 9, #[0, 0]))
#guard decide (result doubling copyArgument #[1073741823] =
  some (.returned 2147483646, #[1073741823, 2147483646]))
#guard decide (result doubling copyArgument #[-1073741824] =
  some (.returned (-2147483648), #[-1073741824, -2147483648]))

private def overflows (argument : Int) : Bool :=
  match doubling.inspect copyArgument #[argument] with
  | .ok (.error (.undefined message)) => message == "signed integer overflow"
  | _ => false

#guard overflows 1073741824
#guard overflows (-1073741825)
#guard errorMessage (doubling.inspect copyArgument #[]) == some "invalid signed-int template entry"
#guard errorMessage (doubling.inspect copyArgument #[2147483648]) == some "invalid signed-int template entry"

-- Reuse hole 0 after the declaration. Its filling still sees only slot 0.
private def repeatedAfterDeclaration : Program :=
  { doubling with code := .seq (.hole ⟨1⟩) (.ret (.hole ⟨0⟩)) }

#guard decide (result repeatedAfterDeclaration copyArgument #[8] = some (.returned 8, #[8, 16]))
#guard errorMessage (repeatedAfterDeclaration.instantiate [.expr .i32 1 (.slot 1), .stmt 2 .skip]) ==
  some "filling outside signed-int scope or introduces a declaration"
#guard errorMessage (doubling.instantiate [.expr .i32 1 (.slot 0)]) == some "missing filling"
#guard errorMessage (doubling.instantiate [.stmt 1 .skip, .stmt 2 .skip]) == some "wrong filling kind"
#guard errorMessage (doubling.instantiate [.expr .i32 2 (.slot 1), .stmt 2 .skip]) ==
  some "expression filling type or context mismatch"
#guard errorMessage (doubling.instantiate [.expr .i32 1 (.literal 2147483648), .stmt 2 .skip]) ==
  some "filling outside signed-int scope or introduces a declaration"
#guard errorMessage (doubling.instantiate [.expr .i32 1 (.slot 0), .stmt 1 .skip]) ==
  some "statement filling context mismatch"
#guard errorMessage (doubling.instantiate [.expr .i32 1 (.slot 0), .stmt 2 (.ret (.slot 2))]) ==
  some "filling outside signed-int scope or introduces a declaration"
#guard errorMessage (doubling.instantiate [.expr .i32 1 (.slot 0), .stmt 2 (.declare [((), .literal 1)])]) ==
  some "filling outside signed-int scope or introduces a declaration"
#guard errorMessage (doubling.instantiate (copyArgument ++ [.stmt 0 .skip])) == some "extra filling"

-- Sequential initializers see earlier declarations, never their own slots.
private def twoLocals : Program :=
  { doubling with locals := doubling.locals ++ [.fixed (.slot 1)], code := .ret (.fixed (.slot 2)) }

#guard decide (result twoLocals copyArgument #[3] = some (.returned 6, #[3, 6, 6]))

private def conditional : Program :=
  { twoLocals with
    code := .branch (.bin .gt (.fixed (.slot 2)) (.fixed (.literal 3)))
      (.ret (.hole ⟨0⟩)) .skip }

#guard decide ((Program.decode conditional.encode).toOption = some conditional)
#guard decide (result conditional copyArgument #[3] = some (.returned 3, #[3, 6, 6]))
#guard decide (result conditional copyArgument #[1] = some (.next, #[1, 2, 2]))

private def rejects (text : String) : Bool := (errorMessage (Program.decode text)).isSome

#guard rejects "(compact-c-i32-v1 1 (return (slot 0)))"
#guard rejects "(compact-c-template-i32-v2 0 ($list) ($list) (skip))"
#guard rejects "(compact-c-template-i32-v1 0 ($list (expr-u32 0)) ($list) (skip))"
#guard rejects "(compact-c-template-i32-v1 0 ($list (stmt-preserve 0)) ($list) (return (expr-hole 0)))"
#guard rejects "(compact-c-template-i32-v1 0 ($list (expr-i32 0)) ($list) (stmt-hole 0))"
#guard rejects "(compact-c-template-i32-v1 0 ($list) ($list) (stmt-hole 0))"
#guard rejects "(compact-c-template-i32-v1 0 ($list (stmt-preserve 0)) ($list) (return (stmt-hole 0)))"
#guard rejects "(compact-c-template-i32-v1 0 ($list (expr-i32 1)) ($list (expr-hole 0)) (skip))"
#guard rejects "(compact-c-template-i32-v1 0 ($list) ($list (fixed (slot 0))) (skip))"
#guard rejects "(compact-c-template-i32-v1 0 ($list) ($list) (seq (skip)))"
#guard rejects "(compact-c-template-i32-v1 0 ($list) ($list) (skip 0))"
#guard rejects "(compact-c-template-i32-v1 0 ($list) ($list) (skip)"
#guard rejects (fixture ++ "(skip)")

#print axioms Program.run_agrees
#print axioms doubling_run

-- Executable inspection of canonical bytes and both statement-hole outcomes.
#eval doubling.encode
#eval (doubling.inspect copyArgument #[20]).toOption.map (·.toOption)
#eval (doubling.inspect testArgument #[0]).toOption.map (·.toOption)

end Silmaril.Compiler.C.Compact.Template
