module

public import Silmaril.Compiler.C.Compact.Template.Defs
public import Silmaril.Compiler.C.Compact.Codec

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Template

open Silmaril.Cerberus.Cabs.Wire

def Contract.emit : Contract → Out → Out
  | .expr .i32 slots => fun out => out |> open_ "expr-i32" |> arg (emitNat slots) |> close
  | .stmt slots => fun out => out |> open_ "stmt-preserve" |> arg (emitNat slots) |> close

def Expr.emit : Expr → Out → Out
  | .fixed term => fun out => out |> open_ "fixed" |> arg term.emit |> close
  | .hole id => fun out => out |> open_ "expr-hole" |> arg (emitNat id.index) |> close
  | .bin op lhs rhs => fun out => out |> open_ op.tag |> arg lhs.emit |> arg rhs.emit |> close

def Stmt.emit : Stmt → Out → Out
  | .skip => fun out => out |> open_ "skip" |> close
  | .ret expr => fun out => out |> open_ "return" |> arg expr.emit |> close
  | .branch test yes no => fun out => out |> open_ "if" |> arg test.emit |> arg yes.emit |> arg no.emit |> close
  | .seq first rest => fun out => out |> open_ "seq" |> arg first.emit |> arg rest.emit |> close
  | .hole id => fun out => out |> open_ "stmt-hole" |> arg (emitNat id.index) |> close

/-- The template wire stores the contract table, ordered initializers and statement
tree. Positional IDs survive encoding, including repeated references. -/
def Program.encode (program : Program) : String :=
  "" |> open_ "compact-c-template-i32-v1" |> arg (emitNat program.arity)
    |> arg (emitList Contract.emit program.contracts) |> arg (emitList Expr.emit program.locals)
    |> arg program.code.emit |> close |> (·.push '\n')

def Contract.decode : Sx → Except String Contract
  | .node "expr-i32" #[slots] => return .expr .i32 (← decodeNat slots)
  | .node "stmt-preserve" #[slots] => return .stmt (← decodeNat slots)
  | _ => throw "invalid compact template contract"

def Expr.decode : Nat → Sx → Except String Expr
  | fuel + 1, .node tag children =>
    match tag, children with
    | "fixed", #[term] => return .fixed (← Compact.Expr.decode (fuel + 1) term)
    | "expr-hole", #[index] => return .hole ⟨← decodeNat index⟩
    | "add", #[lhs, rhs] => return .bin .add (← Expr.decode fuel lhs) (← Expr.decode fuel rhs)
    | "gt", #[lhs, rhs] => return .bin .gt (← Expr.decode fuel lhs) (← Expr.decode fuel rhs)
    | _, _ => throw "invalid compact template expression"
  | _, _ => throw "invalid compact template expression or depth exceeded"

def Stmt.decode (exprFuel : Nat) : Nat → Sx → Except String Stmt
  | fuel + 1, .node tag children =>
    match tag, children with
    | "skip", #[] => return .skip
    | "return", #[term] => return .ret (← Expr.decode exprFuel term)
    | "if", #[test, yes, no] =>
      return .branch (← Expr.decode exprFuel test) (← Stmt.decode exprFuel fuel yes)
        (← Stmt.decode exprFuel fuel no)
    | "seq", #[first, rest] => return .seq (← Stmt.decode exprFuel fuel first) (← Stmt.decode exprFuel fuel rest)
    | "stmt-hole", #[index] => return .hole ⟨← decodeNat index⟩
    | _, _ => throw "invalid compact template statement"
  | _, _ => throw "invalid compact template statement or depth exceeded"

/-- Read one document and check its constructor arities, kinds and lexical scopes.
Filling and entry checks happen separately. -/
def Program.decode (text : String) : Except String Program := do
  let .node "compact-c-template-i32-v1" #[arity, contracts, locals, code] ← read text.toUTF8
    | throw "expected compact-c-template-i32-v1 with arity, contracts, locals and code"
  let fuel := text.utf8ByteSize + 1
  let program : Program := ⟨← decodeNat arity, ← decodeList Contract.decode contracts,
    ← decodeList (Expr.decode fuel) locals, ← Stmt.decode fuel fuel code⟩
  program.check
  return program

end Silmaril.Compiler.C.Compact.Template
