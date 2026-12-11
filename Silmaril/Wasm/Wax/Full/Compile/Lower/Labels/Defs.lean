module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Depth.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Children
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels.Depth

@[expose] public section

/-! # Label definitions to avoid when naming a synthetic loop

The [reference collector](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L392-L518)
visits every operand and body. Only membership matters for name selection. This traversal
uses the shared syntax order, whereas the reference pushes onto an accumulator.

This is a specification separate from the partial `Lower.labelsIn` used in production.
In particular, the latter skips the index of a branch table. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Labels

open Conditions

variable {ι : Type}

/-- Label binders at this node. Each dispatch arm introduces a block. Branch targets,
catch tags and labelled argument names introduce no block labels. -/
def binders : InstrDesc ι → List String
  | .block l .. | .loop l .. | .while_ l .. | .if_ l .. | .tryTable l .. | .try_ l ..
  | .tryCatch l .. => (l.map (·.desc)).toList
  | .dispatch _ _ _ arms => arms.map (·.1.desc)
  | _ => []

/-- A definition at the root or reached along a finite path of direct children. -/
inductive Defines (name : String) : Instr ι → Prop where
  | here {i : Instr ι} (h : name ∈ binders i.desc) : Defines name i
  | nested {i j : Instr ι} (child : j ∈ instrChildren i.desc) (h : Defines name j) : Defines name i

/-- Every direct child has smaller lowering depth, including children in nested lists. -/
theorem child_lt {i j : Instr ι} (h : j ∈ instrChildren i.desc) :
    lowerDepth j < lowerDepth i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.child_lt h

/-- Visit all label definitions, retaining duplicates. -/
def collect (i : Instr ι) : List String :=
  binders i.desc ++ (instrChildren i.desc).attach.flatMap fun ⟨j, _⟩ => collect j
termination_by lowerDepth i
decreasing_by exact child_lt ‹_›

/-- The loop's own label and definitions in the condition, optional step and body.
The allocator adds the enclosing names from its state. -/
def avoid (l : Option Label) (c : Instr ι) (step : Option (Instr ι)) (body : List (Instr ι)) :
    List String :=
  (l.map (·.desc)).toList ++ ([c] ++ step.toList ++ body).flatMap collect

/-- The production name sequence starting at index one. -/
def candidate (k : Nat) : String := if k == 1 then "loop" else s!"loop{k}"

end Silmaril.Wasm.Wax.Full.Lower.Labels
