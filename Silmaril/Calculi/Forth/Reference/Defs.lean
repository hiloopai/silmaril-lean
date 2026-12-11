module

public import Silmaril.Calculi.Forth.Defs
public import Silmaril.Calculi.Forsp.Reference

/-! # Stack words as closures using only reference Forsp bindings -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Reference

open Forsp.Reference (Value Prim World)

/-- The reader expansions of `$x` and `^x`. Push retrieves a value without forcing it. -/
def bind (x : String) (rest : Value) : Value :=
  .pair (.sym "quote") (.pair (.sym x) (.pair (.sym "pop") rest))

def fetch (x : String) (rest : Value) : Value :=
  .pair (.sym "quote") (.pair (.sym x) (.pair (.sym "push") rest))

/-- Local names a, b and c denote the top three operands in pop order. -/
def body : StackOp → Value
  | .dup => bind "a" (fetch "a" (fetch "a" .nil))
  | .drop => bind "a" .nil
  | .swap => bind "a" (bind "b" (fetch "a" (fetch "b" .nil)))
  | .over => bind "a" (bind "b" (fetch "b" (fetch "a" (fetch "b" .nil))))
  | .rot => bind "a" (bind "b" (bind "c" (fetch "b" (fetch "a" (fetch "c" .nil)))))
  | .nip => bind "a" (bind "b" (fetch "a" .nil))
  | .tuck => bind "a" (bind "b" (fetch "a" (fetch "b" (fetch "a" .nil))))
  | .twoDup => bind "a" (bind "b" (fetch "b" (fetch "a" (fetch "b" (fetch "a" .nil)))))
  | .twoDrop => bind "a" (bind "b" .nil)

def name : StackOp → String
  | .dup => "dup"
  | .drop => "drop"
  | .swap => "swap"
  | .over => "over"
  | .rot => "rot"
  | .nip => "nip"
  | .tuck => "tuck"
  | .twoDup => "two-dup"
  | .twoDrop => "two-drop"

def env : Forsp.Env String Int64 Prim :=
  let ops : List StackOp := [.dup, .drop, .swap, .over, .rot, .nip, .tuck, .twoDup, .twoDrop]
  ops.map (fun p => (name p, .closure (body p) Forsp.Reference.env)) ++ Forsp.Reference.env

/-- No source calls or branches in this fragment. Cells can be *arbitrary*
Forsp objects, including symbols, pairs, primitives and closures. -/
abbrev Block := Code Value Empty StackOp

def machine : Machine Value Empty StackOp := ⟨Empty.elim, StackOp.apply, fun _ => false⟩

def encode : Block → Value
  | [] => .nil
  | .lit a :: rest => .pair (.sym "quote") (.pair a (encode rest))
  | .prim op :: rest => .pair (.sym (name op)) (encode rest)
  | .call n :: _ | .branch n _ :: _ => nomatch n

/-- This environment prebinds ordinary stack-word closures. The evaluator,
rules and handler are exactly those of the shared reference profile. -/
def run (n : Nat) (ws : Block) (s : List Value) (w : World) :=
  Forsp.run Forsp.Reference.rules Forsp.Reference.handler n (.start (encode ws) env s w)

/-- Only underflow is possible. On success both environment and world are preserved. -/
inductive Represents (w : World) : Outcome Value → Forsp.ListResult String Int64 Prim World → Prop where
  | ok (s) : Represents w (.ok s) (.done ⟨env, s, w⟩)
  | underflow (st) : Represents w (.error .underflow) (.error .underflow st)

end Silmaril.Calculi.Forth.Reference
