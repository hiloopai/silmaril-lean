module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Defs

/-!
# POPL 2018 λRust head steps

Port of [frozen `popl18` `lang.v` lines 113–350](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L113-350)
at revision `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`
(file SHA-256 `c052de66b07d969b227255260880d546bc7df9efc829a637b86fb6b31835582f`).
The state carries closed recursive values and literals. A pointwise partial heap is
the lookup representation, with finite support for the artifact's finite-map domain.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (InRange Literal LitNe Location LockState)

structure Cell where
  lock : LockState
  value : Value

abbrev Heap := Location → Option Cell

def Heap.empty : Heap := fun _ => none

def Heap.set (heap : Heap) (l : Location) (cell : Cell) : Heap :=
  fun p => if p = l then some cell else heap p

/-- Pointwise form of `init_mem` for a positive signed size. -/
def Heap.initMem (heap : Heap) (l : Location) (size : Int) : Heap :=
  fun p => if InRange l size p then some ⟨.rst 0, .lit .poison⟩ else heap p

/-- Pointwise form of `free_mem` for a positive signed size. -/
def Heap.freeMem (heap : Heap) (l : Location) (size : Int) : Heap :=
  fun p => if InRange l size p then none else heap p

/-- The finite-map invariant on the domain. Closedness of payloads is built into `Value`. -/
def Heap.Finite (heap : Heap) : Prop :=
  ∃ support : List Location, ∀ l, (heap l).isSome → l ∈ support

/-- Literal comparison only consults occupancy. Keep recursive cells present in
the lookup passed to the existing literal-equality judgment. -/
def Heap.literalView (heap : Heap) : Operational.Heap :=
  fun l => (heap l).map fun cell =>
    ⟨cell.lock, match cell.value with
      | .lit literal => literal
      | .recursive .. => .poison⟩

abbrev LitEq (heap : Heap) := Operational.LitEq heap.literalView

/-- The source's `bin_op_eval`. The two equality outcomes are independent. -/
inductive BinOpEval (heap : Heap) : BinOp → Literal → Literal → Literal → Prop where
  | plus (a b : Int) : BinOpEval heap .plus (.int a) (.int b) (.int (a + b))
  | minus (a b : Int) : BinOpEval heap .minus (.int a) (.int b) (.int (a - b))
  | le (a b : Int) : BinOpEval heap .le (.int a) (.int b) (.int (if a ≤ b then 1 else 0))
  | eqTrue {a b} : LitEq heap a b → BinOpEval heap .eq a b (.int 1)
  | eqFalse {a b} : LitNe a b → BinOpEval heap .eq a b (.int 0)
  | offset (l : Location) (i : Int) : BinOpEval heap .offset (.loc l) (.int i) (.loc (l.shift i))

/-- The explicit CAS fault, `App (Lit (LitInt 0)) []` in the artifact. -/
def Expr.stuck : Expr := .app (.lit (.int 0)) []

/-- The artifact's head rules. `control` reuses BetaS and CaseS, including the
let encoding through beta. Writes accept any value. CAS requires literal operands
and a literal in the addressed cell. -/
inductive HeadStep : Expr → Heap → Expr → Heap → List Expr → Prop where
  | control {e result heap} :
      ControlStep e result → HeadStep e heap result heap []
  | binOp {op a b result heap} :
      BinOpEval heap op a b result →
      HeadStep (.binOp op (.lit a) (.lit b)) heap (.lit result) heap []
  | readSc {l n v heap} :
      heap l = some ⟨.rst n, v⟩ →
      HeadStep (.read .sc (.lit (.loc l))) heap v.toExpr heap []
  | readNa1 {l n v heap} :
      heap l = some ⟨.rst n, v⟩ →
      HeadStep (.read .na1 (.lit (.loc l))) heap (.read .na2 (.lit (.loc l)))
        (heap.set l ⟨.rst (n + 1), v⟩) []
  | readNa2 {l n v heap} :
      heap l = some ⟨.rst (n + 1), v⟩ →
      HeadStep (.read .na2 (.lit (.loc l))) heap v.toExpr (heap.set l ⟨.rst n, v⟩) []
  | writeSc {l e v old heap} :
      e.toValue = some v → heap l = some ⟨.rst 0, old⟩ →
      HeadStep (.write .sc (.lit (.loc l)) e) heap (.lit .poison) (heap.set l ⟨.rst 0, v⟩) []
  | writeNa1 {l e v old heap} :
      e.toValue = some v → heap l = some ⟨.rst 0, old⟩ →
      HeadStep (.write .na1 (.lit (.loc l)) e) heap (.write .na2 (.lit (.loc l)) e)
        (heap.set l ⟨.wst, old⟩) []
  | writeNa2 {l e v old heap} :
      e.toValue = some v → heap l = some ⟨.wst, old⟩ →
      HeadStep (.write .na2 (.lit (.loc l)) e) heap (.lit .poison) (heap.set l ⟨.rst 0, v⟩) []
  | casFail {l n e₁ e₂ expected replacement old heap} :
      e₁.toValue = some (.lit expected) → e₂.toValue = some (.lit replacement) →
      heap l = some ⟨.rst n, .lit old⟩ → LitNe expected old →
      HeadStep (.cas (.lit (.loc l)) e₁ e₂) heap (.lit (.int 0)) heap []
  | casSuc {l e₁ e₂ expected replacement old heap} :
      e₁.toValue = some (.lit expected) → e₂.toValue = some (.lit replacement) →
      heap l = some ⟨.rst 0, .lit old⟩ → LitEq heap expected old →
      HeadStep (.cas (.lit (.loc l)) e₁ e₂) heap (.lit (.int 1))
        (heap.set l ⟨.rst 0, .lit replacement⟩) []
  | casStuck {l n e₁ e₂ expected replacement old heap} :
      e₁.toValue = some (.lit expected) → e₂.toValue = some (.lit replacement) →
      heap l = some ⟨.rst n, .lit old⟩ → 0 < n → LitEq heap expected old →
      HeadStep (.cas (.lit (.loc l)) e₁ e₂) heap .stuck heap []
  | alloc {size l heap} :
      0 < size → (∀ i, heap (l.shift i) = none) →
      HeadStep (.alloc (.lit (.int size))) heap (.lit (.loc l)) (heap.initMem l size) []
  | free {size l heap} :
      0 < size → (∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < size) →
      HeadStep (.free (.lit (.int size)) (.lit (.loc l))) heap (.lit .poison)
        (heap.freeMem l size) []
  | fork {child heap} :
      HeadStep (.fork child) heap (.lit .poison) heap [child]

/-- Close a head step under the artifact's left-to-right evaluation contexts.
Spawned expressions are appended by a scheduler, outside the stepping context. -/
inductive ContextStep : Expr → Heap → Expr → Heap → List Expr → Prop where
  | fill (context : Context) {e heap result next children} :
      HeadStep e heap result next children →
      ContextStep (context.fill e) heap (context.fill result) next children

/-- Embed the resolved syntax, including fork children and the explicit CAS fault. -/
def ofResolved : Operational.Expr → Expr
  | .value v => .lit v
  | .read order l => .read order (.lit (.loc l))
  | .write order l v => .write order (.lit (.loc l)) (.lit v)
  | .cas l expected replacement => .cas (.lit (.loc l)) (.lit expected) (.lit replacement)
  | .alloc size => .alloc (.lit (.int size))
  | .free size l => .free (.lit (.int size)) (.lit (.loc l))
  | .fork child => .fork (ofResolved child)
  | .stuck => .stuck

/-- Lift a resolved heap by storing each payload as a CPS literal value. -/
def Heap.ofResolved (heap : Operational.Heap) : Heap :=
  fun l => (heap l).map fun cell => ⟨cell.lock, .lit cell.value⟩

end Silmaril.Semantics.Rust.RustBelt.CPS
