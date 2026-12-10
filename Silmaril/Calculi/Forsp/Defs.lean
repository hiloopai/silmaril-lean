module

/-!
# Forsp objects and machine interface

The same finite tree represents code and data. A program is a pair spine
ending in nil. A pair can contain *any* objects, including callable values.
The optional labels on allocated objects let a primitive observe sharing.
The evaluator ignores these labels when decoding instructions.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

variable {S D P V E K W : Type}

/-- Symbols, literal data and primitive indices have independent alphabets.
A closure stores the complete lexical binding history, newest binding first. -/
inductive Obj (S D P : Type) where
  | nil
  | sym (name : S)
  | data (value : D)
  | prim (op : P)
  | pair (car cdr : Obj S D P) (id : Nat := 0)
  | closure (body : Obj S D P) (env : List (S × Obj S D P)) (id : Nat := 0)
  deriving Repr, BEq

abbrev Env (S D P : Type) := List (S × Obj S D P)
abbrev Stack (S D P : Type) := List (Obj S D P)

/-- Build a proper, unlabelled computation or data list. -/
def Obj.list (xs : List (Obj S D P)) : Obj S D P :=
  xs.foldr (fun x tail => .pair x tail) .nil

/-- First binding wins, including bindings shadowing primitives. -/
def lookup [DecidableEq S] (name : S) : List (S × V) → Option V
  | [] => none
  | (key, value) :: tail => if name = key then some value else lookup name tail

/-- The only reserved instruction is the symbol named by `quote`.
`alloc` supplies a label on thunk creation. Structural models can ignore it. -/
structure Rules (S W : Type) where
  quote : S
  alloc : W → Nat × W := fun w => (0, w)

/-- The persistent environment API. `view` and `load` cross the closure boundary. -/
class EnvOps (S V : outParam Type) (E : Type) where
  lookup : S → E → Option V
  bind : S → V → E → E
  view : E → List (S × V)
  load : List (S × V) → E

/-- The head of the observable list is the top of the stack. -/
class StackOps (V : outParam Type) (K : Type) where
  push : V → K → K
  pop? : K → Option (V × K)
  view : K → List V
  load : List V → K

instance [DecidableEq S] : EnvOps S V (List (S × V)) where
  lookup := lookup
  bind k v e := (k, v) :: e
  view := id
  load := id

instance : StackOps V (List V) where
  push := List.cons
  pop? xs := match xs with
    | [] => none
    | x :: tail => some (x, tail)
  view := id
  load := id

/-- Only the environment is local to a call. Stack and world flow across returns. -/
structure Store (E K W : Type) where
  env : E
  stack : K
  world : W
  deriving Repr, BEq

inductive Fault (S : Type) where
  | unbound (name : S)
  | missingQuote
  | improperCode
  | underflow
  | expectedSymbol
  | expectedPair
  | primitive (message : String)
  deriving Repr, BEq, DecidableEq

/-- A primitive can continue, apply a value, or enter dynamically built code
in a fresh lexical scope. Its returned store is also observable on failure. -/
inductive Action (S D P : Type) where
  | next
  | force (value : Obj S D P)
  | compute (body : Obj S D P)
  | fail (fault : Fault S)
  deriving Repr, BEq

universe u

/-- Effects may have a larger computation carrier, as for weak interaction trees. -/
abbrev HandlerM (m : Type → Type u) (S D P E K W : Type) :=
  P → Store E K W → m (Action S D P × Store E K W)

abbrev Handler (S D P E K W : Type) := HandlerM Id S D P E K W

/-- A symbol resolution and the application of its binding are separate steps. -/
inductive Control (S D P : Type) where
  | code (body : Obj S D P)
  | force (value rest : Obj S D P)
  deriving Repr, BEq

structure Config (S D P E K W : Type) where
  ctrl : Control S D P
  store : Store E K W
  kont : List (Obj S D P × E) := []
  deriving Repr, BEq

def Config.start (body : Obj S D P) (env : E) (stack : K) (world : W) :
    Config S D P E K W :=
  ⟨.code body, ⟨env, stack, world⟩, []⟩

/-- `more` is a resumable configuration. At the fuel boundary it says
nothing by itself about whether the computation diverges. -/
inductive Result (S D P E K W : Type) where
  | more (cfg : Config S D P E K W)
  | done (store : Store E K W)
  | error (fault : Fault S) (store : Store E K W)
  deriving Repr, BEq

abbrev ListStore (S D P W : Type) := Store (Env S D P) (Stack S D P) W
abbrev ListConfig (S D P W : Type) := Config S D P (Env S D P) (Stack S D P) W
abbrev ListResult (S D P W : Type) := Result S D P (Env S D P) (Stack S D P) W
abbrev ListHandler (S D P W : Type) := Handler S D P (Env S D P) (Stack S D P) W

/-- Relations admit partial and nondeterministic primitive interpretations. -/
abbrev PrimSpec (S D P W : Type) :=
  P → ListStore S D P W → Action S D P × ListStore S D P W → Prop

def graph (h : ListHandler S D P W) : PrimSpec S D P W :=
  fun p st reply => h p st = reply

/-- The six carrier types of a machine. No operations or laws are needed
to form its configurations, replies or observations. -/
structure Carriers where
  S : Type
  D : Type
  P : Type
  E : Type
  K : Type
  W : Type

namespace Carriers

abbrev lists (S D P W : Type) : Carriers := ⟨S, D, P, Env S D P, Stack S D P, W⟩

variable (A : Carriers)

abbrev Value := Obj A.S A.D A.P
abbrev Store := Forsp.Store A.E A.K A.W
abbrev Config := Forsp.Config A.S A.D A.P A.E A.K A.W
abbrev Result := Forsp.Result A.S A.D A.P A.E A.K A.W
abbrev Reply := Action A.S A.D A.P × A.Store
abbrev Handler := Forsp.Handler A.S A.D A.P A.E A.K A.W

end Carriers

namespace Reference

/-- The safe core and arithmetic/inspection primitives of the C interpreter. -/
inductive Prim where
  | push | pop | cons | car | cdr | eq | cswap | tag | read | print
  | stack | env | sub | mul | nand | lsh | rsh
  deriving Repr, BEq, DecidableEq

abbrev Value := Obj String Int64 Prim

/-- I/O is a stream of already-read objects and a log of printed objects. -/
structure World where
  input : List Value := []
  output : List Value := []
  fresh : Nat := 1
  deriving Repr, BEq

end Reference
end Silmaril.Calculi.Forsp
