module

public import Silmaril.Wasm.Modules

@[expose] public section

/-! # Lossless recovery of expression trees from stack code

Wax writes WebAssembly code as nested expressions. To decompile a function body, its flat
instruction sequence must be read back as trees: `local.get 0; local.get 1; i32.add` is the
tree `i32.add(local.get 0, local.get 1)`. This file defines that reading, `fold`, together with
its inverse `flatten`.

The reading follows upstream Wax (`v0.3.0`, `src/lib-conversion/from_wasm.ml`, the
`Stack` module of the conversion):

* each instruction consumes some operands and produces some results (`Arity`, supplied by an
  `Oracle`, typically computed from the validation context);
* an instruction takes as its arguments only the trees directly on top of the stack that
  produce exactly one value each, up to its operand count. The source order is
  preserved, so no evaluation is reordered;
* operands it cannot take this way are left as `holes`. They are values an earlier tree (a
  statement, a multi-value producer, a polymorphic instruction) left on the operand stack.
  Wax writes them `_`. No `let` temporaries are introduced;
* the bodies of `block`, `loop`, `if` and `try_table` are read recursively.

Nothing is dropped or reordered: `flatten (fold O s e) = e` for **every** oracle and every
instruction sequence, valid or not, reachable or dead (`Fold.Thms`). The oracle only
decides how much nesting is recovered, never what code is represented.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Fold

open Silmaril.Wasm

/-! ## Structured bodies -/

/-- Replace the bodies of a structured instruction, in the order of `Instr.bodies`. Other
instructions, and a list of the wrong length, leave the instruction unchanged. -/
def withBodies : Instr → List Expr → Instr
  | .block bt _, [b] => .block bt b
  | .loop bt _, [b] => .loop bt b
  | .tryTable bt cs _, [b] => .tryTable bt cs b
  | .if_ bt _ _, [t, e] => .if_ bt t e
  | i, _ => i

/-- The instruction with its bodies emptied: a tree node's head. -/
def head (i : Instr) : Instr := withBodies i (i.bodies.map fun _ => [])

/-! ## Trees -/

/-- A folded term. `node h k args bodies` is the instruction `h` (bodies emptied), whose first
`k` operands are holes and whose remaining operands are the trees `args`, and whose
structured bodies are the forests `bodies`. -/
inductive Term where
  | node (head : Instr) (holes : Nat) (args : List Term) (bodies : List (List Term))
  deriving Repr

mutual
/-- The instructions of a term: its arguments' code, then the instruction itself. -/
def Term.flatten : Term → List Instr
  | .node h _ args bodies => flattenList args ++ [withBodies h (flattenBodies bodies)]

/-- A forest flattens tree by tree. -/
def flattenList : List Term → List Instr
  | [] => []
  | t :: ts => t.flatten ++ flattenList ts

/-- Each body flattens to an expression. -/
def flattenBodies : List (List Term) → List Expr
  | [] => []
  | b :: bs => flattenList b :: flattenBodies bs
end

/-! ## Oracles -/

/-- Operands consumed and results produced by one instruction. -/
structure Arity where
  ins : Nat
  outs : Nat
  deriving DecidableEq, Repr

/-- The information `fold` needs, threaded through a state `σ` (for the typed instance, the
validation context and the operand stack). -/
structure Oracle (σ : Type) where
  /-- The arity of `i` in state `s`, and the state after it. -/
  step : σ → Instr → Arity × σ
  /-- The initial state of the `k`-th body of the structured instruction `i` in state `s`. -/
  body : σ → Instr → Nat → σ

/-! ## Reading -/

/-- A work stack entry: a tree and the number of values it produces. The top is the head of
the list. -/
abbrev Entry := Term × Nat

/-- Take up to `n` single-value trees from the top of the stack, stopping at the first entry
that does not produce exactly one value. Returns them in source order, and the rest. -/
def takeArgs : Nat → List Entry → List Term × List Entry
  | 0, stk => ([], stk)
  | _ + 1, [] => ([], [])
  | n + 1, (t, k) :: stk =>
    if k = 1 then
      let (args, rest) := takeArgs n stk
      (args ++ [t], rest)
    else ([], (t, k) :: stk)

/-- Push the node for instruction `i` of arity `a` with folded bodies `bodies`. -/
def push (i : Instr) (a : Arity) (bodies : List (List Term)) (stk : List Entry) : List Entry :=
  let (args, rest) := takeArgs a.ins stk
  (.node (head i) (a.ins - args.length) args bodies, a.outs) :: rest

/-- The forest of a work stack, in source order. -/
def forest (stk : List Entry) : List Term := stk.reverse.map Prod.fst

variable {σ : Type} (O : Oracle σ)

mutual
/-- Read a sequence onto the work stack `stk`, starting in state `s`. -/
def foldSeq (s : σ) (stk : List Entry) : List Instr → List Entry
  | [] => stk
  | i :: is => foldSeq (O.step s i).2 (push i (O.step s i).1 (foldBodies s i) stk) is

/-- Read the bodies of a structured instruction. -/
def foldBodies (s : σ) : Instr → List (List Term)
  | .block bt b => [forest (foldSeq (O.body s (.block bt b) 0) [] b)]
  | .loop bt b => [forest (foldSeq (O.body s (.loop bt b) 0) [] b)]
  | .tryTable bt cs b => [forest (foldSeq (O.body s (.tryTable bt cs b) 0) [] b)]
  | .if_ bt t e =>
    [forest (foldSeq (O.body s (.if_ bt t e) 0) [] t),
      forest (foldSeq (O.body s (.if_ bt t e) 1) [] e)]
  | _ => []
end

/-- **The reading** of an instruction sequence as a forest, from state `s`. -/
def fold (s : σ) (e : List Instr) : List Term := forest (foldSeq O s [] e)

/-- The total number of holes in a forest. -/
def holeCount : List Term → Nat
  | [] => 0
  | .node _ k args bodies :: ts => k + holeCount args + holeCountBodies bodies + holeCount ts
where
  holeCountBodies : List (List Term) → Nat
    | [] => 0
    | b :: bs => holeCount b + holeCountBodies bs

end Silmaril.Wasm.Wax.Full.Decompile.Fold
