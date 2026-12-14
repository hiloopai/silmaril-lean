module

public import Silmaril.Calculi.Forth.Typed.Defs
public import Silmaril.Wasm.Execution.ForthSource.Defs
public import Silmaril.Wasm.Execution.ForthVM.Defs

/-! # Source erasure, target instructions and finite dictionary expansion -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthSource

open Silmaril.Calculi.Forth

def Op.source : Op → Word Cell Nat Concrete.Prim
  | .dup => .prim (.stack .dup)
  | .drop => .prim (.stack .drop)
  | .swap => .prim (.stack .swap)
  | .add => .prim .add
  | .sub => .prim .sub
  | .mul => .prim .mul
  | .lit n => .lit (BitVec.ofNat 32 n.val)

def Op.target : Op → Word Cell Empty ForthVM.Prim
  | .dup => .prim .dup
  | .drop => .prim .drop
  | .swap => .prim .swap
  | .add => .prim .add
  | .sub => .prim .sub
  | .mul => .prim .mul
  | .lit n => .lit (BitVec.ofNat 32 n.val)

/-- A stack-independent expansion certificate. Only call and return
instructions disappear. Every emitted operation erases to its source word. -/
inductive Expands (src : Source) : Body → List Body → Program → Prop where
  | halt : Expands src [] [] ⟨[], 1⟩
  | ret {k ks p} : Expands src k ks p → Expands src [] (k :: ks) p.advance
  | call {a body ws ks p} : src.dict a = some body → Expands src body (ws :: ks) p →
      Expands src (.call a :: ws) ks p.advance
  | emit (op : Op) {ws ks p} : Expands src ws ks p →
      Expands src (op.source :: ws) ks (Program.emit op p)

/-- The bounds concern all executions from a singleton input stack. -/
structure Certificate (parsed : Concrete.Program) (p : Program) : Prop where
  screened : screenProgram parsed = .ok ()
  expansion : Expands (Variants.Signed.compile 32 parsed) (Variants.Signed.compile 32 parsed).main [] p
  cost : p.fuel ≤ budget
  length : p.ops.length ≤ 8
  shape : check p.ops 1 = .ok ()

/-- Single cell sort. A primitive profile must succeed on every input
prefix of the given length and preserve every untouched tail. -/
def stackSpec : Typed.Spec Cell Concrete.Prim Unit where
  cell _ _ := True
  lit _ := ()
  literal _ := trivial
  flag _ := False
  prim op effect := ∀ xs : List Cell, xs.length = effect.input.length →
    ∃ ys : List Cell, ys.length = effect.output.length ∧
      ∀ tail, Variants.Signed.apply op (xs ++ tail) = .ok (ys ++ tail)

end Silmaril.Wasm.Execution.ForthSource
