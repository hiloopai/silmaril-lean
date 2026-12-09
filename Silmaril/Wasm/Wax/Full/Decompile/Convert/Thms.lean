module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Convert.Packed

@[expose] public section

/-! # Conversion of plain memory instructions

These equations describe production conversion of nodes and recovered trees. Memory index and
address type validation belong to the module input stage. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Convert

/-- Local field conversion at index zero preserves both other import counters.
Validation and the check excluding memory exports happen before this step. -/
theorem importField_memory (m : Wasm.Module) (nf ng : Nat) (env name : String)
    (mt : Wasm.MemoryType) (hi : memoryImports m = [mt]) (hd : m.memories = []) :
    importField m (nf, ng) ⟨env, name, .memory mt⟩ =
      .ok (L (.import_ (L env.toUTF8.toList) (L ⟨ident (memName 0),
        .memory (match mt.address with | .i32 => .i32 | .i64 => .i64)
          (some (UInt64.ofNat mt.limits.min.val, mt.limits.max.map fun x => UInt64.ofNat x.val))
          none false, [stringAttr "import" name]⟩)), (nf, ng)) := by
  simp [importField, hi, hd]
  rfl

theorem importField_memory_otherLayout (m : Wasm.Module) (nf ng : Nat) (env name : String)
    (mt : Wasm.MemoryType) (h : ¬ ((memoryImports m).length = 1 ∧ m.memories = [])) :
    importField m (nf, ng) ⟨env, name, .memory mt⟩ =
      .error (.outOfDomain "an imported memory must be the only memory") := by
  simp only [importField, ite_eq_right h]
  rfl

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

/-! ## Packed integer accesses -/

theorem node_packedLoad (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (w : Wasm.PackSize) (s : Wasm.Signedness) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (p : Instr Loc) {addr : Wasm.AddrType}
    (hw : w.width < t.width) (ha : Wasm.Validation.MemArgOk a addr w.width) :
    node tys d (.intLoad t (some (w, s)) x a) [p] [] =
      .ok (packedLoad t w s x a p, []) := by
  simp [node, packedArgOk, hw, scalar_align ha]; rfl

theorem node_packedStore (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (w : Wasm.PackSize) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (p v : Instr Loc) {addr : Wasm.AddrType}
    (hw : w.width < t.width) (ha : Wasm.Validation.MemArgOk a addr w.width) :
    node tys d (.intStore t (some w) x a) [p, v] [] =
      .ok (packedStore t w x a p v, []) := by
  simp [node, packedArgOk, hw, scalar_align ha]; rfl

theorem node_packedLoad_malformed (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (w : Wasm.PackSize) (s : Wasm.Signedness) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ 1 ∨ bs ≠ []) :
    node tys d (.intLoad t (some (w, s)) x a) ops bs =
      .error (.outOfDomain "malformed packed load node") := by
  rcases ops with _ | ⟨p, _ | rest⟩ <;> cases bs <;> first | rfl | simp at h

theorem node_packedStore_malformed (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (w : Wasm.PackSize) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat))
    (h : ops.length ≠ 2 ∨ bs ≠ []) :
    node tys d (.intStore t (some w) x a) ops bs =
      .error (.outOfDomain "malformed packed store node") := by
  rcases ops with _ | ⟨p, _ | ⟨v, _ | rest⟩⟩ <;> cases bs <;> first | rfl | simp at h

/-- A further cast acts on the result left on the stack, preserving the load's own cast. -/
theorem assemble_packedLoad_cast (tys : List Wasm.SubType) (d : Nat) (t : Wasm.IntType)
    (w : Wasm.PackSize) (s : Wasm.Signedness) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (p : Instr Loc) (c : Wasm.ConvertOp) (target : CastType) (hc : convert c = .inl target)
    (pre : List (Instr Loc)) (used : List Nat) :
    let load := packedLoad t w s x a p
    assemble tys d (.convert c) 0 [(pre, load, used)] [] =
      .ok (pre ++ [load], mk (.cast hole target), used) := by
  have hp : hasParams (packedLoad t w s x a p) = false := rfl
  have hf : foldable (packedLoad t w s x a p) = true := rfl
  cases pre <;> simp [assemble, capacity, needsUnfoldable, hp, hf, node, hc] <;> rfl

theorem render_packedLoad (n prec : Nat) (t : Wasm.IntType) (w : Wasm.PackSize) (s : Wasm.Signedness)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) (addr : String)
    (hp : Render.expr n Render.pAssign p = .ok addr) :
    Render.expr n prec (packedLoad t w s x a p) =
      .ok (Render.paren (prec > Render.pAs)
        (s!"{memName x.toNat}.load{w.width}({addr}, offset: {a.offset.val}, align: {2 ^ a.align.val})" ++
         s!" as {Render.numType (intNumType t)}_{Render.signage (signage s)}")) :=
  Proofs.Wasm.Wax.Full.Decompile.Convert.Packed.render_packedLoad n prec t w s x a p addr hp

theorem render_packedStore (n prec : Nat) (t : Wasm.IntType) (w : Wasm.PackSize)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p v : Instr Loc) (addr value : String)
    (hp : Render.expr n Render.pAssign p = .ok addr)
    (hv : Render.expr n Render.pAssign v = .ok value) :
    Render.expr n prec (packedStore t w x a p v) =
      .ok (Render.paren (prec > Render.pPostfix)
        (s!"{memName x.toNat}.store{w.width}({addr}, ({value} : {Render.numType (intNumType t)}), " ++
         s!"offset: {a.offset.val}, align: {2 ^ a.align.val})")) :=
  Proofs.Wasm.Wax.Full.Decompile.Convert.Packed.render_packedStore n prec t w x a p v addr value hp hv

end Silmaril.Wasm.Wax.Full.Decompile.Convert
