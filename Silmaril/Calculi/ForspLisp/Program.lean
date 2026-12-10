module

public import Silmaril.Calculi.ForspLisp.Host

/-!
# The fixed Forsp program

The block notation abbreviates tails of Forsp instruction lists. Only the
constant interpreter is assembled. Guest programs enter as quoted literals.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp.Host

def call (x : Name) (rest : Obj) : Obj := .pair (.sym x) rest

def quote (v rest : Obj) : Obj := call .quote (.pair v rest)

def pop (x : Name) (rest : Obj) : Obj := quote (.sym x) (call (.prim .pop) rest)

def push (x : Name) (rest : Obj) : Obj := quote (.sym x) (call (.prim .push) rest)

inductive Block where
  | stop
  | again
  | lit (c : Cell) (rest : Block)
  | save (x : Var) (rest : Block)
  | get (x : Var) (rest : Block)
  | op (w : Word) (rest : Block)
  | test (tag : Tag) (yes no : Block)

/-- A test expands to `'tag hasTag (yes) (no) choose $selected selected`. -/
def Block.code : Block → Obj
  | .stop => .nil
  | .again => push .self (call .self .nil)
  | .lit c rest => quote (.data c) rest.code
  | .save x rest => pop (.var x) rest.code
  | .get x rest => push (.var x) rest.code
  | .op w rest => call (.prim (.word w)) rest.code
  | .test t y n =>
    quote (.data (.label t)) <| call (.prim .hasTag) <|
    .pair y.code (.pair n.code (call (.prim .choose) (pop .selected (call .selected .nil))))

/-- Maximum number of core transitions including returns, excluding the
recursive callee of `again`. -/
def Block.cost : Block → Nat
  | .stop => 1
  | .again => 6
  | .lit _ r => 1 + r.cost
  | .get _ r | .save _ r => 3 + r.cost
  | .op _ r => 2 + r.cost
  | .test _ y n => 13 + max y.cost n.cost

namespace Program
open Block

/-- Pop in the listed order (first name takes the top). -/
def take (xs : List Var) (r : Block) : Block := xs.foldr save r

/-- Push in the listed order (last name ends up on top). -/
def put (xs : List Var) (r : Block) : Block := xs.foldr get r

def fail (e : Fault) : Block := lit (.fault e) <| op .mkError again

/-- The stack contains a reply and the saved continuation. -/
def reply : Block :=
  test .ok (op .unpack <| op .mkRet again)
    (op .unpack <| take [.arg, .k] <| get .arg <| op .mkError again)

def constant : Block :=
  op .unpack <| take [.arg, .env] <| get .arg <| op .datum <| op .mkRet again

/-- Choose how to interpret the outer form. No operand has been evaluated. -/
def interpretForm : Block :=
  test .literal constant <|
  test .quote constant <|
  test .var (op .unpack <| op .lookup reply) <|
  test .lam (op .unpack <| op .closure <| op .mkRet again) <|
  test .branch
    (op .unpack <| take [.test, .yes, .no, .env] <|
     put [.env, .no, .yes] <| op .mkBranch <| put [.env, .test] <| op .mkEval again) <|
  test .app
    (op .unpack <| take [.f, .args, .env] <|
     put [.env, .args] <| op .mkCall <| put [.env, .f] <| op .mkEval again) <|
  take [.tmp, .env, .k] <| fail .badForm

def evaluate : Block := op .unpack <| op .view interpretForm

def selectArm (arm : Var) : Block :=
  save .tmp <| put [.k, .env, arm] <| op .mkEval again

/-- Resume the top guest frame. Only the chosen arm goes into an eval state. -/
def deliver : Block :=
  op .unpack <|
  test .halt (save .tmp <| op .mkDone again) <|
  test .branch
    (op .unpack <| take [.yes, .no, .env, .k] <| op .truth <|
     test .yes (selectArm .yes) (selectArm .no)) <|
  test .call
    (op .unpack <| take [.args, .env, .k, .f] <|
     put [.k, .env] <| lit (.vals []) <| put [.args, .f] <| op .mkArgs again) <|
  op .unpack <| take [.f, .args, .vals, .env, .k, .arg] <|
  put [.k, .env, .vals, .arg] <| op .cons <| put [.args, .f] <| op .mkArgs again

/-- Bind the optional recursive name, then the parameter, in the saved
environment. The caller's environment has already been discarded. -/
def enterClosure : Block :=
  take [.f, .vals, .env] <| get .vals <|
  test .single
    (op .unpack <| save .arg <| get .f <| op .unpack <| op .unpack <|
     take [.body, .param, .recName] <|
     put [.f, .recName] <| op .bind <| put [.arg, .param] <| op .bind <|
     get .body <| op .mkEval again)
    (take [.tmp, .k] <| fail .arity)

def applyValue : Block :=
  test .closure enterClosure <|
  test .builtin
    (op .unpack <| take [.f, .vals, .env] <|
     get .vals <| op .reverse <| get .f <| op .invoke reply) <|
  take [.tmp, .vals, .env, .k] <| fail .notCallable

/-- Evaluate operands left to right, accumulating values in reverse order. -/
def arguments : Block :=
  op .unpack <|
  test .empty (save .tmp applyValue) <|
  op .unpack <| take [.arg, .args, .f, .vals, .env] <|
  put [.env, .vals, .args, .f] <| op .mkCollect <|
  put [.env, .arg] <| op .mkEval again

def transition : Block := test .eval evaluate (test .ret deliver arguments)

/-- Stack on entry, top first: state, guest fuel. -/
def loop : Block :=
  test .final (take [.s, .tmp] <| get .s stop) <|
  save .s <| test .zero (save .tmp <| get .s stop) <|
  op .pred <| get .s transition

end Program

/-- `($self ... ^self self) $self ^self self`. Calls always enter
with the same captured host environment, even after a local binding. -/
def body : Obj := pop .self Program.loop.code

def interpreter : Obj := .pair body (pop .self (push .self (call .self .nil)))

/-- Quote a raw S-expression and construct the initial state on the stack. -/
def load (fuel : Nat) (e : Datum) (code : Obj) : Config :=
  .start (quote (.data (.fuel fuel)) <| quote (.data (.kont .halt)) <|
    quote (.data (.env [])) <| quote (.data (.expr e)) <|
    call (.prim (.word .mkEval)) code) bindings [] ()

def start (fuel : Nat) (e : Datum) : Config := load fuel e interpreter

/-- Run the identical loop from a suspended guest state. -/
def resume (fuel : Nat) (s : State) : Config :=
  .start (quote (.data (.fuel fuel)) (quote (.data (.state s)) interpreter)) bindings [] ()

/-- Includes setup and one extra invocation for the final budget/terminal check. -/
def budget (fuel : Nat) : Nat := 16 + (fuel + 1) * (3 + Program.loop.cost)

/-- The only accepted observation is a finished host with one state on its stack. -/
def observe : Result → Option State
  | .done ⟨_, [.data (.state s)], _⟩ => some s
  | _ => none

end Silmaril.Calculi.ForspLisp.Host

namespace Silmaril.Calculi.ForspLisp

/-- Execute the Forsp machine. `none` would indicate a host fault, an unexpected
stack, or insufficient host fuel. Guest errors and suspension are both `some`. -/
def interpret (p : Profile) (n : Nat) (e : Datum) : Option State :=
  Host.observe (Forsp.run Host.rules (Host.handler p) (Host.budget n) (Host.start n e))

end Silmaril.Calculi.ForspLisp
