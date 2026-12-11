module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels.Coverage

public section

/-! # Fresh loop names and symbolic branch targets

`fresh` characterizes the actual allocator for any avoidance list. `fresh_while` supplies
the complete structural list. The production control lane still uses partial `labelsIn`.
`while_lookup` compares the resulting names without assuming that scan covers every
definition or proving its executable termination.

`Resolve.label` looks up a symbolic target by `idxOf?` in a stack of optional names,
innermost first. The comparison fixes the other frames and a source reference. It
does not assert equality of entire lowered programs or stability of unbound references. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Labels

open Conditions

variable {ι : Type}

/-- One step of the structural traversal. -/
theorem collect_eq (i : Instr ι) :
    collect i = binders i.desc ++ (instrChildren i.desc).flatMap collect :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.collect_eq i

/-- Exactly the names defined at some node, including in branch-table indices. -/
theorem mem_collect (x : String) (i : Instr ι) : x ∈ collect i ↔ Defines x i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.mem_collect x i

/-- The first unused candidate, within one more attempt than there are names to avoid. -/
theorem fresh (T : Typing) (s : LState) (avoid : List String) :
    ∃ k, 1 ≤ k ∧ k ≤ (s.labels ++ avoid).length + 1 ∧
      ((freshLoopLabel avoid).run T).run s = .ok (candidate k, s) ∧
      candidate k ∉ s.labels ++ avoid ∧
      ∀ j, 1 ≤ j → j < k → candidate j ∈ s.labels ++ avoid :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.fresh T s avoid

/-- Using the structural list avoids every enclosing, user-supplied and nested label. -/
theorem fresh_while (T : Typing) (s : LState) (l : Option Label) (c : Instr ι)
    (step : Option (Instr ι)) (body : List (Instr ι)) :
    ∃ name, ((freshLoopLabel (avoid l c step body)).run T).run s = .ok (name, s) ∧
      name ∉ s.labels ∧ name ∉ (l.map (·.desc)).toList ∧
      ∀ i ∈ [c] ++ step.toList ++ body, ¬ Defines name i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.fresh_while T s l c step body

/-- Changing one frame preserves lookup exactly when a closer binder wins or neither name matches. -/
theorem lookup_iff (inner outer : List (Option String)) (x a b : String) (diff : a ≠ b) :
    (inner ++ some a :: outer).idxOf? (some x) =
      (inner ++ some b :: outer).idxOf? (some x) ↔
    some x ∈ inner ∨ (x ≠ a ∧ x ≠ b) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.lookup_iff inner outer x a b diff

/-- The production and structural choices agree on lookup for names bound in an inner frame
or listed in the enclosing lowering state, even when the choices differ. -/
theorem while_lookup (T : Typing) (s : LState) (l : Option Label) (c : TypedInstr)
    (step : Option TypedInstr) (body : List TypedInstr) :
    ∃ a b, ((freshLoopLabel ((l.map (·.desc)).toList ++
        labelsIn ([c] ++ step.toList ++ body))).run T).run s = .ok (a, s) ∧
      ((freshLoopLabel (avoid l c step body)).run T).run s = .ok (b, s) ∧
      ∀ (inner outer : List (Option String)) (x : String), some x ∈ inner ∨ x ∈ s.labels →
        (inner ++ some a :: outer).idxOf? (some x) =
          (inner ++ some b :: outer).idxOf? (some x) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Labels.while_lookup T s l c step body

/-- The synthetic back-edge follows the body and step, inside the unlabelled if.
Their nested scopes have closed by then. -/
theorem back_edge (name : String) (outer : List (Option String)) :
    (none :: some name :: outer).idxOf? (some name) = some 1 := by
  simp [List.idxOf?_cons]

end Silmaril.Wasm.Wax.Full.Lower.Labels
