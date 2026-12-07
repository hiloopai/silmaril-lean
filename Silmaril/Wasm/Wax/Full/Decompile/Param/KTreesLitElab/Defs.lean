module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs

@[expose] public section

/-! # Flexible literal cells during elaboration

An `i32` literal's cell holds the flexible type `.number` until its context settles it. An integer
operator on two flexible operands merges them as `.int`. The context that settles it is a merge
with a typed operand, a call's argument check, or the function's result check.

* `FlexInt v`: `v` is `.number` or `.int`. `TorFlex T v`: `v` is `.valtype T` or flexible.
* `StoreInvS st base T rs`: `StoreInv st base T`, except that the roots in `rs` may hold a
  flexible integer type instead of `T`. With `rs = []` it is `StoreInv` (`storeInvS_nil`). After a
  subtree is elaborated, the only exception is the root of the subtree's own cell.
* `litDepth t b` and `litCells t`: the dispatcher fuel a literal needs below its own unit, and the
  cells it makes. An `i32` literal is one flexible cell, and a negation costs one unit and reuses
  the cell. An `i64` literal is ascribed (`e : i64`), which costs one more unit and makes the
  result cell.
* `kLitAt t b lo lop li lc`: the literal `litWax t b` at the given locations, with no hints. The
  hints are what relocation forces. An `i32` literal is `n` or `-n`, and an `i64` literal is the
  same under `(… : i64)`. `litTypedOf i k` is the typed tree elaboration builds for it, with the
  literal's cell `k`. An `i64` ascription's result cell is `k + 1`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- A flexible integer type. -/
def FlexInt (v : InferredType) : Prop := v = .number ∨ v = .int

/-- A type that is `T` or flexible. -/
abbrev TorFlex (T : IValType) (v : InferredType) : Prop := v = .valtype T ∨ FlexInt v

/-- `StoreInv`, with the roots in `rs` allowed a flexible integer type. -/
def StoreInvS (st : Store) (base : Nat) (T : IValType) (rs : List Cell) : Prop :=
  StoreDesc st ∧ (∀ c d, base ≤ c → st.nodes[c]? = some (Node.link d) → base ≤ d) ∧
    (∀ c w, base ≤ c → st.nodes[c]? = some (Node.root w) → w = .valtype T ∨ (c ∈ rs ∧ FlexInt w))

/-- The dispatcher fuel a literal `litWax t b` needs below its own unit: one for a negation, and
one for the `i64` ascription. -/
def litDepth : (t : Silmaril.Wasm.IntType) → BitVec t.width → Nat
  | .i32, b => if b.toInt < 0 then 1 else 0
  | .i64, b => if b.toInt < 0 then 2 else 1

/-- The cells a literal makes: the literal's own, and for `i64` the ascription's result. -/
def litCells : Silmaril.Wasm.IntType → Nat
  | .i32 => 1
  | .i64 => 2

/-- A literal's magnitude, negated when the value is negative, at the given locations. -/
def litCoreAt (z : Int) (lo lop li : Loc) : Instr Loc :=
  if z < 0 then .mk (.unOp ⟨.neg, lop⟩ (.mk (.int (toString z.natAbs)) li {})) lo {}
  else .mk (.int (toString z.natAbs)) lo {}

/-- The literal `litWax t b` at the given locations. -/
def kLitAt : (t : Silmaril.Wasm.IntType) → BitVec t.width → Loc → Loc → Loc → Loc → Instr Loc
  | .i32, b, lo, lop, li, _ => litCoreAt b.toInt lo lop li
  | .i64, b, lo, lop, li, lc => .mk (.cast (litCoreAt b.toInt lo lop li) (.ascribed .i64)) lc {}

/-- The typed tree of a literal, with the literal's cell `k`. -/
def litTypedOf : Instr Loc → Nat → TypedInstr
  | .mk (.int s) lo h, k => .mk (.int s) (annot #[k] lo) h
  | .mk (.unOp op (.mk (.int s) li lh)) lo h, k =>
    .mk (.unOp op (.mk (.int s) (annot #[k] li) lh)) (annot #[k] lo) h
  | .mk (.cast (.mk (.int s) lo h) typ) lc ch, k =>
    .mk (.cast (.mk (.int s) (annot #[k] lo) h) typ) (annot #[k + 1] lc) ch
  | .mk (.cast (.mk (.unOp op (.mk (.int s) li lh)) lo h) typ) lc ch, k =>
    .mk (.cast (.mk (.unOp op (.mk (.int s) (annot #[k] li) lh)) (annot #[k] lo) h) typ)
      (annot #[k + 1] lc) ch
  | _, _ => .mk .nop (annot #[] Loc.dummy) {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
