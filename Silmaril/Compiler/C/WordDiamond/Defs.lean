module

public import Silmaril.Compiler.C.Flow.Defs
public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.Defs

/-! A C17 leaf-function fragment for the x86-64 SysV LP64 value profile.
Both parameters and the return are unqualified `unsigned long` (64 bits).
Only equality tests and unsigned addition/subtraction of parameter values
are admitted. This profile models values at the function boundary. -/

@[expose] public section
namespace Silmaril.Compiler.C.WordDiamond

open Silmaril.Machine.Lir (Word ofBool)
open Silmaril.Machine.SeaOfNodes.Diamond.RTL (WordOp WordDiamond PortTy word args)
open Silmaril.SSA.RVSDG (Origin Wires)
open Silmaril.SSA.SeaOfNodes.Diamond (dataPorts)

inductive Parameter where
  | first | second
  deriving DecidableEq, Repr

inductive Comparison where
  | eq | ne
  deriving DecidableEq, Repr

inductive Arithmetic where
  | add | sub
  deriving DecidableEq, Repr

structure Binary (Op : Type) where
  op : Op
  left : Parameter
  right : Parameter
  deriving DecidableEq, Repr

/-- The function signature is fixed. The body is an `if` with a return in each arm.
Separating tests from returned expressions keeps the C `int` comparison result
out of unsigned arithmetic. -/
structure Body where
  test : Binary Comparison
  yes : Binary Arithmetic
  no : Binary Arithmetic
  deriving DecidableEq, Repr

/-- This fragment has no import, type, or state declaration forms. Function
names are unique and every definition has the fragment's fixed signature. -/
structure Module where
  imports : List Empty := []
  types : List Empty := []
  state : List Empty := []
  functions : List (String × Body)
  uniqueSymbols : (functions.map Prod.fst).Nodup

def Module.find? (m : Module) (symbol : String) : Option Body :=
  (m.functions.find? (fun decl => decl.1 == symbol)).map Prod.snd

def Parameter.read (x y : Word) : Parameter → Word
  | .first => x
  | .second => y

def Comparison.eval (op : Comparison) (x y : Word) : Bool :=
  match op with
  | .eq => x == y
  | .ne => x != y

def Arithmetic.eval (op : Arithmetic) (x y : Word) : Word :=
  match op with
  | .add => x + y
  | .sub => x - y

def Binary.eval {Op Result : Type} (evalOp : Op → Word → Word → Result)
    (expr : Binary Op) (x y : Word) : Result :=
  let left := expr.left.read x y
  let right := expr.right.read x y
  evalOp expr.op left right

abbrev Expr := Binary Comparison ⊕ Binary Arithmetic

def Body.toFlow (body : Body) : Flow.Stmt Empty Expr :=
  .branch (.inl body.test) (.ret (.inr body.yes)) (.ret (.inr body.no))

/-- Parameter reads are pure. The modeled evaluation reads left then right, and
the statement evaluator runs only the selected arm. The comparison's C `int`
result (0 or 1) is embedded in a word for the Flow branch test. -/
def semantics {σ : Type} (x y : Word) : Flow.Semantics Empty Expr σ Word Empty where
  eval
    | .inl test => Flow.Step.pure (ofBool (test.eval Comparison.eval x y))
    | .inr expr => Flow.Step.pure (expr.eval Arithmetic.eval x y)
  initLocal decl := nomatch decl
  truth value := Flow.Step.pure (value != 0)

def Body.run {σ : Type} (body : Body) (x y : Word) (state : σ) :
    Except Empty (Flow.Control Word × σ) :=
  body.toFlow.run (semantics x y) state

def Parameter.wire {past : List (List PortTy)} : Parameter → Origin args past (.value word)
  | .first => .arg .head
  | .second => .arg (.tail .head)

def Binary.wires {Op : Type} {past : List (List PortTy)} (expr : Binary Op) :
    Wires args past (dataPorts [word, word]) :=
  .cons expr.left.wire (.cons expr.right.wire .nil)

def Comparison.lower : Comparison → WordOp [word, word] .predicate
  | .eq => .eq
  | .ne => .ne

def Arithmetic.lower : Arithmetic → WordOp [word, word] word
  | .add => .add
  | .sub => .sub

abbrev Producers : List (List PortTy) := [[.value .predicate], [.value word], [.value word]]

/-- Producers are scheduled at entry. Both arm expressions are total and pure,
so their values can be computed before dispatch. The Phi stores the false
predecessor first, then the true predecessor. -/
def Body.toDiamond (body : Body) : WordDiamond Producers where
  dataflow :=
    .cons body.test.op.lower body.test.wires
      (.cons body.yes.op.lower body.yes.wires (.cons body.no.op.lower body.no.wires .nil))
  predicate := .output (0 : Fin 3) .head
  phi := ⟨⟨.onFalse⟩, fun
    | .first => .output (2 : Fin 3) .head
    | .second => .output (1 : Fin 3) .head⟩

/-- Syntactic graph of the translation, including producer wires, branch
polarity, and predecessor-indexed Phi inputs. -/
def Body.LowersTo (body : Body) (target : WordDiamond Producers) : Prop :=
  target = body.toDiamond

end Silmaril.Compiler.C.WordDiamond
