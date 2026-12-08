module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Conversion of memory size and growth

These equations describe production conversion of nodes and recovered trees. Memory index and
address type validation belong to the module input stage. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Convert

theorem node_memorySize (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx) :
    node tys d (.memorySize x) [] [] =
      .ok (method "size" (mk (.get (ident (memName x.toNat)))) [], []) := rfl

/-- The argument is preserved verbatim, including a hole for a value already on the stack. -/
theorem node_memoryGrow (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (delta : Instr Loc) :
    node tys d (.memoryGrow x) [delta] [] =
      .ok (method "grow" (mk (.get (ident (memName x.toNat)))) [delta], []) := rfl

theorem node_memorySize_malformed (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops ≠ [] ∨ bs ≠ []) :
    node tys d (.memorySize x) ops bs = .error (.outOfDomain "malformed memory.size node") := by
  cases ops <;> cases bs <;> first | rfl | simp at h

theorem node_memoryGrow_malformed (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ 1 ∨ bs ≠ []) :
    node tys d (.memoryGrow x) ops bs = .error (.outOfDomain "malformed memory.grow node") := by
  rcases ops with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> cases bs <;> first | rfl | simp at h

theorem term_memorySize (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx) :
    term tys d (.node (.memorySize x) 0 [] []) =
      .ok ([], method "size" (mk (.get (ident (memName x.toNat)))) [], []) := rfl

theorem term_memoryGrow_hole (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx) :
    term tys d (.node (.memoryGrow x) 1 [] []) =
      .ok ([], method "grow" (mk (.get (ident (memName x.toNat)))) [hole], []) := rfl

/-- Growth keeps the operand's statements and label uses. A block with parameters must
stay a statement, so the call reads its result through a hole. -/
theorem term_memoryGrow (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (t : Fold.Term) (pre : List (Instr Loc)) (delta : Instr Loc) (used : List Nat)
    (ht : term tys d t = .ok (pre, delta, used)) :
    term tys d (.node (.memoryGrow x) 0 [t] []) =
      if hasParams delta then
        .ok (pre ++ [delta], method "grow" (mk (.get (ident (memName x.toNat)))) [hole], used)
      else .ok (pre, method "grow" (mk (.get (ident (memName x.toNat)))) [delta], used) := by
  rw [term, terms, ht, terms, forests]
  change assemble tys d (.memoryGrow x) 0 [(pre, delta, used)] [] = _
  cases pre <;> cases hp : hasParams delta <;>
    simp [assemble, capacity, needsUnfoldable, hp, node_memoryGrow]

end Silmaril.Wasm.Wax.Full.Decompile.Convert
