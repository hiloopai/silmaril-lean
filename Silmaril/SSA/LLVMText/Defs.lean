module

public import Silmaril.SSA.LLVMText.Quote
public import Silmaril.SSA.SQLite.LLVMLifting.Defs
public import Silmaril.SSA.SimpleProfiles.Syntax

/-! # LLVM getter quotation and lowering to Neel Krishnaswami's typed SSA

`llvm% r#"…"#` gives a `Checked` value indexed by the literal. The source
model observes a defined return and the caller's whole heap. A successful
fresh local alloca is modeled by its typed contents, separate from that heap.
-/

@[expose] public section

namespace Silmaril.SSA.LLVMText

open SQLite.LLVMLifting (constantBlock load? Ready)
open SimpleProfiles

/-- The only store initializes the slot with the incoming pointer. Neither
reload can alias a caller write. Without a spill both uses refer to the input. -/
def Getter.pointers (g : Getter) (p : BitVec 64) : BitVec 64 × BitVec 64 :=
  match g.spill with
  | none => (p, p)
  | some _ =>
    let slot : BitVec 64 := p
    (slot, slot)

/-- Follow the true or false edge of the recorded comparison. -/
def Getter.takesRead (g : Getter) (p : BitVec 64) : Bool :=
  let cond := if g.testEq then p == 0#64 else p != 0#64
  if cond then !g.testEq else g.testEq

/-- Evaluate the incoming phi operand on the taken path only. The integer
literal is a scalar LLVM block. Failure includes an invalid inbounds GEP,
insufficient alignment or extent, or a denied grant. -/
def Getter.eval (g : Getter) (obj : Span) (grants : Grants) (heap : Heap)
    (p : BitVec 64) : Option (BitVec 32 × Heap) :=
  let (tested, base) := g.pointers p
  let value := if g.takesRead tested then
    load? obj grants heap .i32 base g.gep.offset g.align
  else ((constantBlock 0#32).eval .nil).toOption
  value.map fun v => (v, heap)

/-- The erasure guard is vacuous on null. The SSA interpreter still checks
permissions on the four bytes read from a non-null argument. -/
def Getter.Safe (g : Getter) (obj : Span) (p : BitVec 64) : Prop :=
  p ≠ 0#64 → Ready obj .i32 p g.gep.offset g.align
  deriving Decidable

abbrev Target := Body memory .imp ⟨[.ptr], some .i32⟩

/-- Hide the private spill and lower the phi to a case. The case binder
shifts the original argument by one slot. -/
def Getter.translate (g : Getter) : Target where
  term := .case (.pop (S := memory.ssa) PureOp.isNull (.var .z))
    (literal .i32 0#32)
    (loadAt .i32 (.s .z) g.gep.offset)
  finite := by simp [acyclic, literal, loadAt]

/-- Semantic translation criterion for *any* proposed SSA body. -/
def Getter.Translates (g : Getter) (body : Target) : Prop :=
  ∀ obj p, g.Safe obj p → ∀ grants heap,
    (body.tree (p, ())).runMem grants heap = g.eval obj grants heap p

/-- Run the SSA body only when erasing the LLVM memory guard is justified. -/
def Getter.run (g : Getter) (obj : Span) (grants : Grants) (heap : Heap)
    (p : BitVec 64) : Option (BitVec 32 × Heap) :=
  if g.Safe obj p then (g.translate.tree (p, ())).runMem grants heap else none

end Silmaril.SSA.LLVMText
