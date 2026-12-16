module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Thms

/-!
# Recursively scoped scalar MLIR control

This Silmaril extension reuses the native SSA contexts, operand lists,
opcodes and terminators. A region's terminator fixes its interface.
Control may occur before any terminator, including a loop condition.
The target is Neel Krishnaswami's λ_iter. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR

abbrev Ctx := List Arith.Width

/-- The possible region boundaries of a conditional and a while. -/
inductive Kind where
  | yield (results : Ctx)
  | condition (payload : Ctx)
  | enter (args saved : Ctx)

abbrev Kind.Term : Kind → Ctx → Type
  | .yield R => SCF.Yield R
  | .condition P => SCF.Condition P
  | .enter A C => SCF.IfWhile.Enter A C

abbrev Kind.Value : Kind → Type
  | .yield R => Arith.Env R
  | .condition P => Bool × Arith.Env P
  | .enter A C => Arith.Env A × Arith.Env C

def Kind.read : (k : Kind) → {Γ : Ctx} → k.Term Γ → Arith.Env Γ → k.Value
  | .yield _, _, t, x => t.eval x
  | .condition _, _, t, x => t.eval x
  | .enter _ _, _, t, x => t.eval x

/-- All subregions are recursive. A branch sees the entire enclosing
scope. A loop body also sees the selected setup values, below its
arguments. Only explicitly yielded branch results cross the join. -/
inductive Block (O : Pure.OpSignature) : Ctx → Kind → Type where
  | done {Γ k} (t : k.Term Γ) : Block O Γ k
  | letOp {Γ args w k} (op : O args w) (xs : Pure.Operands Γ args)
      (next : Block O (w :: Γ) k) : Block O Γ k
  | letIf {Γ J k} (test : Arith.Var Γ Pure.i1)
      (yes no : Block O Γ (.yield J)) (next : Block O (J ++ Γ) k) : Block O Γ k
  | letWhile {Γ S P C k} (setup : Block O Γ (.enter S C))
      (before : Block O (scope S C Γ) (.condition P)) (after : Block O (scope P C Γ) (.yield S))
      (next : Block O (scope P C Γ) k) : Block O Γ k

variable {O : Pure.OpSignature} {I J R : Ctx} {k : Kind}

/-- Include a straight-line region without changing any variable indices. -/
def plain (k : Kind) : {Γ : Ctx} → Pure.Code O k.Term Γ → Block O Γ k
  | _, .terminator t => .done t
  | _, .letOp op xs rest => .letOp op xs (plain k rest)

def fromArm : SCF.IfWhile.Arm O I J → Block O I (.yield J)
  | .straight c => plain (.yield J) c
  | .loop l => .letWhile (plain (.enter _ _) l.setup) (plain (.condition _) l.before)
      (plain (.yield _) l.after) (plain (.yield J) l.tail)

/-- Identify a program return with the outermost yield. -/
def embed (p : SCF.IfWhile.Program O I R) : Block O I (.yield R) :=
  .letIf p.test (fromArm p.onTrue) (fromArm p.onFalse)
    (plain (.yield R) (p.cont.mapTerm (fun (.ret xs) => .yield xs)))

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
