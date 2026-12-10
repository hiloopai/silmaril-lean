module

public import Silmaril.Calculi.Forsp.Reference

/-!
# Forsp programs

These are object lists after reader expansion. In particular the `if`
binding, its use as a first-class value, and recursion are ordinary
Forsp code as in the examples of Anthony Bonkoski (see README.md).
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Examples

open Reference (Value)

def quote (v : Value) : List Value := [.sym "quote", v]

def push (name : String) : List Value := quote (.sym name) ++ [.sym "push"]

def pop (name : String) : List Value := quote (.sym name) ++ [.sym "pop"]

def define (name : String) (body : List Value) : List Value :=
  [Obj.list body] ++ pop name

/-- `($x x) $force`. A primitive invoked through this closure acts in
its *local* environment. Direct primitive invocation can affect its caller. -/
def forceDef : List Value := define "force" (pop "x" ++ [.sym "x"])

/-- `^if (test) (yes) (no) endif`. Only the selected block is forced. -/
def conditional : List Value :=
  define "if" ([.sym "force", .sym "cswap"] ++ pop "_" ++ [.sym "force"]) ++
  define "endif" (pop "f" ++ pop "t" ++ pop "c" ++ pop "fn" ++
    push "f" ++ push "t" ++ push "c" ++ [.sym "fn"])

/-- Delayed self-application. No binding sees itself at definition time. -/
def recursion : List Value :=
  let self := Obj.list (pop "x" ++ [Obj.list (push "x" ++ [.sym "x"]), .sym "f"])
  define "Y" (pop "f" ++ [self, self, .sym "force"]) ++
  define "rec" (pop "g" ++ [Obj.list (push "g" ++ [.sym "Y"])])

/-- The article's factorial uses a suspended test, a passive base value,
a recursive thunk and a first-class conditional. -/
def factorial (n : Int64) : Value :=
  let pred := push "n" ++ [.data 1, .sym "-"]
  let test := Obj.list (push "n" ++ [.data 0, .sym "eq"])
  let recur := Obj.list (pred ++ [.sym "self"] ++ push "n" ++ [.sym "*"])
  let body := pop "self" ++ pop "n" ++ push "if" ++ [test, .data 1, recur, .sym "endif"]
  Obj.list (forceDef ++ conditional ++ recursion ++ [Obj.list body, .sym "rec"] ++
    pop "factorial" ++ [.data n, .sym "factorial", .sym "print"])

/-- `(($x ^x x) $w ^w w)`, the self-application loop. -/
def omega : Value :=
  Obj.list (define "w" (pop "x" ++ push "x" ++ [.sym "x"]) ++ push "w" ++ [.sym "w"])

end Silmaril.Calculi.Forsp.Examples
