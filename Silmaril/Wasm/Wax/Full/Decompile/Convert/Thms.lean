module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Conversion of plain memory instructions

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

/-! ## Three-operand memory instructions -/

theorem node_memoryFill (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (dst value len : Instr Loc) :
    node tys d (.memoryFill x) [dst, value, len] [] =
      .ok (method "fill" (mk (.get (ident (memName x.toNat)))) [dst, value, len], []) := rfl

theorem node_memoryCopy_same (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (dst src len : Instr Loc) :
    node tys d (.memoryCopy x x) [dst, src, len] [] =
      .ok (method "copy" (mk (.get (ident (memName x.toNat)))) [dst, src, len], []) := by
  simp only [node, ↓reduceIte]
  rfl

/-- The distinct source is a static name ahead of the three operands, which may contain holes. -/
theorem node_memoryCopy_distinct (tys : List Wasm.SubType) (d : Nat) (x y : Wasm.MemIdx)
    (h : x ≠ y) (dst src len : Instr Loc) :
    node tys d (.memoryCopy x y) [dst, src, len] [] =
      .ok (method "copy" (mk (.get (ident (memName x.toNat))))
        [mk (.get (ident (memName y.toNat))), dst, src, len], []) := by
  simp only [node, ite_eq_right h]
  rfl

theorem node_memoryFill_malformed (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ 3 ∨ bs ≠ []) :
    node tys d (.memoryFill x) ops bs = .error (.outOfDomain "malformed memory.fill node") := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩ <;> cases bs <;> first | rfl | simp at h

theorem node_memoryCopy_malformed (tys : List Wasm.SubType) (d : Nat) (x y : Wasm.MemIdx)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ 3 ∨ bs ≠ []) :
    node tys d (.memoryCopy x y) ops bs = .error (.outOfDomain "malformed memory.copy node") := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩ <;> cases bs <;> first | rfl | simp at h

theorem term_memoryFill_holes (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx) :
    term tys d (.node (.memoryFill x) 3 [] []) =
      .ok ([], method "fill" (mk (.get (ident (memName x.toNat)))) [hole, hole, hole], []) := rfl

theorem term_memoryCopy_same_holes (tys : List Wasm.SubType) (d : Nat) (x : Wasm.MemIdx) :
    term tys d (.node (.memoryCopy x x) 3 [] []) =
      .ok ([], method "copy" (mk (.get (ident (memName x.toNat)))) [hole, hole, hole], []) := by
  simp [term, terms, forests, assemble, node_memoryCopy_same]

theorem term_memoryCopy_distinct_holes (tys : List Wasm.SubType) (d : Nat) (x y : Wasm.MemIdx)
    (h : x ≠ y) :
    term tys d (.node (.memoryCopy x y) 3 [] []) =
      .ok ([], method "copy" (mk (.get (ident (memName x.toNat))))
        [mk (.get (ident (memName y.toNat))), hole, hole, hole], []) := by
  simp [term, terms, forests, assemble, node_memoryCopy_distinct _ _ _ _ h]

/-! ## Full-width scalar accesses -/

/-- The direct node guard admits every alignment allowed by module validation. -/
theorem scalar_align {a : Wasm.MemArg} {addr : Wasm.AddrType} {w : Nat}
    (h : Wasm.Validation.MemArgOk a addr w) : a.align.val ≤ Nat.log2 (w / 8) := by
  have hn : 0 < w / 8 := lt_of_lt_of_le (Nat.pow_pos (by decide)) h.1
  exact (Nat.le_log2 (Nat.ne_of_gt hn)).mpr h.1

theorem node_intLoad (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) {addr : Wasm.AddrType}
    (h : Wasm.Validation.MemArgOk a addr t.width) :
    node tys d (.intLoad t none x a) [p] [] =
      .ok (scalarCall false (.int t) x a [p], []) := by
  simp [node, scalarNode, Wasm.NumType.width, scalar_align h]; rfl

theorem node_floatLoad (tys : List Wasm.SubType) (d : Nat) (t : Wasm.FloatType)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) {addr : Wasm.AddrType}
    (h : Wasm.Validation.MemArgOk a addr t.width) :
    node tys d (.floatLoad t x a) [p] [] =
      .ok (scalarCall false (.float t) x a [p], []) := by
  simp [node, scalarNode, Wasm.NumType.width, scalar_align h]; rfl

theorem node_intStore (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p v : Instr Loc) {addr : Wasm.AddrType}
    (h : Wasm.Validation.MemArgOk a addr t.width) :
    node tys d (.intStore t none x a) [p, v] [] =
      .ok (scalarCall true (.int t) x a [p, v], []) := by
  simp [node, scalarNode, Wasm.NumType.width, scalar_align h]; rfl

theorem node_floatStore (tys : List Wasm.SubType) (d : Nat) (t : Wasm.FloatType)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p v : Instr Loc) {addr : Wasm.AddrType}
    (h : Wasm.Validation.MemArgOk a addr t.width) :
    node tys d (.floatStore t x a) [p, v] [] =
      .ok (scalarCall true (.float t) x a [p, v], []) := by
  simp [node, scalarNode, Wasm.NumType.width, scalar_align h]; rfl

theorem scalarNode_malformed (store : Bool) (t : Wasm.NumType) (x : Wasm.MemIdx)
    (a : Wasm.MemArg) (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ (if store then 2 else 1) ∨ bs ≠ [] ∨ Nat.log2 (t.width / 8) < a.align.val) :
    scalarNode store t x a ops bs = .error (.outOfDomain "malformed scalar memory access") := by
  rcases h with h | h | h <;> simp [scalarNode, h, Nat.not_le.mpr] <;> rfl

/-- Avoid fusing an ordinary i32 load and an i64 extension into a packed i64 load. -/
theorem foldable_load32 (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) :
    foldable (scalarCall false (.int .i32) x a [p]) = true := by
  change ("load" ++ "32" == "load32") = true
  decide

theorem assemble_load32_extend (tys : List Wasm.SubType) (d : Nat) (s : Wasm.Signedness)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc)
    (pre : List (Instr Loc)) (used : List Nat) :
    let load := scalarCall false (.int .i32) x a [p]
    assemble tys d (.convert (.extend s)) 0 [(pre, load, used)] [] =
      .ok (pre ++ [load], mk (.cast hole (.signedtype .i64 (signage s) false)), used) := by
  have hp : hasParams (scalarCall false (.int .i32) x a [p]) = false := rfl
  cases pre <;> simp [assemble, capacity, needsUnfoldable, hp, foldable_load32, node, convert] <;> rfl

end Silmaril.Wasm.Wax.Full.Decompile.Convert
