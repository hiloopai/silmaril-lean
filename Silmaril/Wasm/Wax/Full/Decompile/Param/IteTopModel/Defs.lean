module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs

@[expose] public section

/-! # The shared `if` model, all-`i32`

This is the interface that the source, elaboration and lowering lanes target for the explicit
`if` model of #9505. The domain is **all-`i32`**: the condition `c`, both branches `a`, `b` and
the result are `i32`. That is exactly the matching domain:
* the decompiler profile `ETrees` types an `ite` only with an `i32` condition;
* production `Elab` checks an `if` condition against exactly `i32`, with no coercion
  (`Elab.Control`, `checkWith … i32`);
* production `Lower` emits the condition's code then the `if`, with no conversion
  (`Lower.Control`).

An `i64` result needs an `i32` condition with `i64` branches. That is not this model, and #9505's
read-back (one type `t` throughout) does not cover it. It is a separate extension.

**The confirmed instance.** One top-level unlabelled `if` with an explicit `else`. Its condition
and both branches are rotation-free `BTree`s at `i32` (`iNoRot`). Each branch is a single
statement.

* `iFns c a b`: the decompiler profile's one function `run : (i32, i32) → i32`, whose body is
  `ite i32 c a b`.
* `iWax c a b`: the body statement `if c => i32 { a } else { b }`. It is
  `.if_ none ⟨[], [i32]⟩ (c.wax .i32) ⟨[a.wax .i32]⟩ (some ⟨[b.wax .i32]⟩)`, and the decompiled AST
  is `boundModuleAst .i32 [iWax c a b]` (`ast_i`). This is the statement the parser (I1) and the
  elaborator's `elabFuncWith` packaging (I2) are stated against.
* `iNoRot c a b`: all three subtrees are rotation-free.
* `iDepth c a b = max c.depth (max a.depth b.depth) + 1`: the depth of the `if`, with `ite`
  weighing one like a block. At function level, production elaboration needs
  `max c.depth (max a.depth b.depth) ≤ 99997`, which is `iDepth c a b + 2 ≤ 100000`. That has
  the same form as the `BTree` lowering bound `e.depth + 2 ≤ Lower.dispatchFuel`. The `if` is
  top-level only; an `if` under blocks or operands would need `ite` to weigh two.
* `iMod c a b` and `iAst c a b`: the Core module and the expected decompiled AST.
* `itLowered c a b`: the explicit lowered model, the single-function module around
  `iteTopTcode .i32 c a b`.
* `Task.lowerIT c a b`: the **lowering premise**, stated here and not proved. Every module equal
  to `iAst c a b` up to locations lowers to exactly `itLowered c a b`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The one function `run : (i32, i32) → i32` with body `if c => i32 { a } else { b }`. -/
def iFns (c a b : BTree) : List (String × EFn) :=
  [("run", (([.int .i32, .int .i32], .int .i32),
    .ite (.int .i32) (c.toE .i32) (a.toE .i32) (b.toE .i32)))]

/-- The body statement `if c => i32 { a } else { b }`. -/
def iWax (c a b : BTree) : Instr Loc :=
  Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ (c.wax .i32)
    (Convert.L [a.wax .i32]) (some (Convert.L [b.wax .i32])))

/-- All three subtrees are rotation-free. -/
def iNoRot (c a b : BTree) : Bool := c.NoRot && a.NoRot && b.NoRot

/-- The depth of the `if`: one more than its deepest subtree. -/
def iDepth (c a b : BTree) : Nat := max c.depth (max a.depth b.depth) + 1

/-- The Core module. -/
def iMod (c a b : BTree) : Silmaril.Wasm.Module := etreesMod (iFns c a b)

/-- The expected decompiled AST. -/
def iAst (c a b : BTree) : Module Loc := etreesAst (iFns c a b)

/-- The explicit lowered model. -/
def itLowered (c a b : BTree) : Target.Text.Module := oneFuncLowered .i32 (iteTopTcode .i32 c a b)

/-- **The lowering premise** of the `if` model (not proved here). -/
def Task.lowerIT (c a b : BTree) : Prop :=
  ∀ p, SameUpToLoc p (iAst c a b) → Lower.lowerModule p = .ok (itLowered c a b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
