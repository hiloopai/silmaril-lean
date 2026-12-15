module

public import Silmaril.Wasm.Instructions

/-! # Balanced dispatch on an unsigned builtin index -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch

inductive Tree where
  | leaf (index : Nat)
  | branch (cut : BitVec 32) (left right : Tree)

/-- Split `count` consecutive indices in half. The depth budget makes the
builder structurally recursive. `plan` provides enough levels for all leaves. -/
def split : Nat → Nat → Nat → Tree
  | 0, lo, _ => .leaf lo
  | depth + 1, lo, count =>
    if count ≤ 1 then .leaf lo
    else
      let half := count / 2
      .branch (BitVec.ofNat 32 (lo + half)) (split depth lo half)
        (split depth (lo + half) (count - half))

/-- The last leaf, index `n`, covers every out-of-range index. -/
def plan (n : Nat) : Tree := split (n.log2 + 1) 0 (n + 1)

/-- Counts the nested comparisons introduced by dispatch itself. -/
def Tree.height : Tree → Nat
  | .leaf _ => 0
  | .branch _ l r => max l.height r.height + 1

def Tree.select (id : BitVec 32) : Tree → Nat
  | .leaf i => i
  | .branch cut l r => if id.toNat < cut.toNat then l.select id else r.select id

def Tree.emit (selector : Expr) (body : Nat → Expr) : Tree → Expr
  | .leaf i => body i
  | .branch cut l r =>
    selector ++ [.intConst .i32 cut, .intRelOp .i32 (.lt .unsigned),
      .if_ (.value (.num (.int .i32))) (l.emit selector body) (r.emit selector body)]

/-- Inline dispatch. The selector must be safe to read repeatedly and leave
the frame and store unchanged. The empty table runs only the fallback.
An array gives constant-time access to each arm during generation. -/
def emit (selector : Expr) (arms : List Expr) (fallback : Expr) : Expr :=
  let table := arms.toArray
  (plan arms.length).emit selector (fun i => table[i]?.getD fallback)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch
