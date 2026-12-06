module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalPolicy
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Readback
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.IndirectCall.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import all Init.Data.Repr

@[expose] public section

/-! # Read-back of explicit-index indirect and tail calls

* **parametric instruction inverse** (`callIndirect_step`, `returnCallIndirect_step`): under
  `CanonicalPolicy.extended` the canonical tokens `call_indirect t (type y)` and
  `return_call_indirect t (type y)` are read back for every `t`, `y` and tail. The builder side
  (`callIndirect_tree`, `returnCallIndirect_tree`) is context-dependent and takes the type lookup
  `functionType? J y = some ft` as an explicit hypothesis.
* **witness** (`indirectModule`): its canonical tree is evaluated by the kernel (`syntax_ind`, with
  `import all Init.Data.Repr` for the builder's `toString`). The extended canonical parser reads it
  back exactly (`parseCanonical_ind_extended`), by `simp` through the production parser with
  numeral lemmas from `Cli.Text.toNat?_toString`, since core `String.toNat?` does not reduce in
  the kernel. The disabled policy rejects it (`parseCanonical_ind_legacy`). `parseSupported?`
  therefore reads it on the canonical path (`parseSupported_ind`), and with `WatProfile`
  (`type0_funcTypeAt`, explicit) the exact round trip follows (`canonicalReadback_ind`).
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem parseTypeUse_index (y : TypeIdx) :
    parseTypeUse? (L [K "type", K (toString y.toNat)]) = some y := by
  unfold parseTypeUse?
  rw [toList?_listOf]
  exact (index_inverse y).2

/-- Under the extended policy, `call_indirect t (type y)` is read back whatever follows. -/
theorem callIndirect_step (t : TableIdx) (y : TypeIdx) (fuel : Nat) (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1)
        (K "call_indirect" :: K (toString t.toNat) :: L [K "type", K (toString y.toNat)] :: rest)
        .extended =
      (parseInstructionsFuel? fuel rest .extended).map (.callIndirect t y :: ·) := by
  have ht : parseIndex? (K t.toNat.repr) = some t := (index_inverse t).2
  have hy : parseTypeUse? (.cons (K "type") (.cons (K y.toNat.repr) .nil)) = some y :=
    parseTypeUse_index y
  simp [parseInstructionsFuel?, CanonicalPolicy.extended, ht, hy, Option.map_eq_bind]

theorem returnCallIndirect_step (t : TableIdx) (y : TypeIdx) (fuel : Nat)
    (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1)
        (K "return_call_indirect" :: K (toString t.toNat) ::
          L [K "type", K (toString y.toNat)] :: rest) .extended =
      (parseInstructionsFuel? fuel rest .extended).map (.returnCallIndirect t y :: ·) := by
  have ht : parseIndex? (K t.toNat.repr) = some t := (index_inverse t).2
  have hy : parseTypeUse? (.cons (K "type") (.cons (K y.toNat.repr) .nil)) = some y :=
    parseTypeUse_index y
  simp [parseInstructionsFuel?, CanonicalPolicy.extended, ht, hy, Option.map_eq_bind]

/-- The canonical builder, given the context-dependent type lookup explicitly. -/
theorem callIndirect_tree {J : Text.Core.IdCtx} {t : TableIdx} {y : TypeIdx} {ft : FuncType}
    (hy : functionType? J y = some ft) (f : Nat) :
    instructionTreeAtFuel? (f + 1) J (.callIndirect t y) =
      some [K "call_indirect", K (toString t.toNat), L [K "type", K (toString y.toNat)]] := by
  simp [instructionTreeAtFuel?, instructionSyntaxAt?, hy, (index_inverse t).1,
    (index_inverse y).1]

theorem returnCallIndirect_tree {J : Text.Core.IdCtx} {t : TableIdx} {y : TypeIdx}
    {ft : FuncType} (hy : functionType? J y = some ft) (f : Nat) :
    instructionTreeAtFuel? (f + 1) J (.returnCallIndirect t y) =
      some [K "return_call_indirect", K (toString t.toNat),
        L [K "type", K (toString y.toNat)]] := by
  simp [instructionTreeAtFuel?, instructionSyntaxAt?, hy, (index_inverse t).1,
    (index_inverse y).1]

/-! ## The witness -/

section Witness

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall

theorem syntax_ind : moduleSyntax? indirectModule = some indirectTree := by
  decide +kernel

theorem parseNat_zero : parseNat? (K "0") = some 0 := by
  have h : (K "0" : Text.SExp) = K (toString (0 : Nat)) := by decide +kernel
  rw [h]
  exact Cli.Text.toNat?_toString 0

theorem parseNat_seven : parseNat? (K "7") = some 7 := by
  have h : (K "7" : Text.SExp) = K (toString (7 : Nat)) := by decide +kernel
  rw [h]
  exact Cli.Text.toNat?_toString 7

theorem parseModule_ind_extended : parseModule? indirectTree .extended = some indirectModule := by
  simp [parseModule?, indirectTree, indirectType, indirectFunc, parseFields?, parseType?,
    parseFunction?, parseInstructions?, parseInstructionsFuel?, parseTypeUse?, parseLocals?,
    parseIndex?, parseNat_zero, parseNat_seven, CanonicalPolicy.extended, syntaxNodes, toList?,
    Wasm.Idx.ofNat?, parseParameters?, parseResults?, parseValue?]
  rfl

theorem parseCanonical_ind_extended :
    parseCanonicalWith? .extended indirectTree = some indirectModule := by
  unfold parseCanonicalWith?
  rw [parseModule_ind_extended, Option.bind_eq_bind, Option.bind_some, syntax_ind]
  simp

/-- The disabled policy rejects the witness (its function bodies end in the new heads). -/
theorem parseModule_ind_legacy : parseModule? indirectTree = none := by
  simp [parseModule?, indirectTree, indirectType, indirectFunc, parseFields?, parseType?,
    parseFunction?, parseInstructions?, parseInstructionsFuel?, parseTypeUse?, parseLocals?,
    parseIndex?, parseNat_zero, parseNat_seven, syntaxNodes, toList?, Wasm.Idx.ofNat?,
    parseParameters?, parseResults?, parseValue?, callIndirect_head_none]

theorem parseCanonical_ind_legacy : parseCanonical? indirectTree = none := by
  unfold parseCanonical? parseCanonicalWith?
  rw [parseModule_ind_legacy]
  rfl

/-- **`parseSupported?` reads the witness on the canonical path.** -/
theorem parseSupported_ind : parseSupported? indirectTree = some indirectModule := by
  unfold parseSupported?
  rw [parseCanonical_ind_extended]

/-- Type index 0 names the function type `(i32) → i32`: the context-dependent premise of
`InstrOK.callIndirect`/`returnCallIndirect` and of the canonical builder. -/
theorem type0_funcTypeAt : FuncTypeAt indirectModule ty0 :=
  ⟨true, [], { params := [i32T], results := [i32T] }, rfl⟩

theorem profile_ind : WatProfile indirectModule := by
  refine ⟨?_, by simp [indirectModule], by simp [indirectModule], by simp [indirectModule],
    by simp [indirectModule], ?_, by simp [indirectModule], by simp [indirectModule],
    by simp [indirectModule]⟩
  · intro rt hrt
    simp only [indirectModule, List.mem_cons, List.not_mem_nil, or_false] at hrt
    subst hrt
    refine ⟨by simp [U32Len], fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact ⟨by simp [U32Len], by simp [U32Len], by simp [U32Len]⟩
  · intro f hf
    simp only [indirectModule, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      refine ⟨type0_funcTypeAt, by simp [U32Len], fun i hi => ?_⟩ <;>
      change _ ∈ [_, _, _] at hi <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
      rcases hi with rfl | rfl | rfl
    · exact .leaf (.intConst _ _)
    · exact .leaf (.localGet _)
    · exact .callIndirect _ type0_funcTypeAt
    · exact .leaf (.intConst _ _)
    · exact .leaf (.localGet _)
    · exact .returnCallIndirect _ type0_funcTypeAt

/-- **Exact round trip** through canonical Core WAT, on the extended canonical path.
The text is the existential one from `renderModule_exec_total`; no theorem fixes the string. -/
theorem canonicalReadback_ind : canonicalReadback? indirectModule = some indirectModule := by
  obtain ⟨x, text, hx, ht, hlex⟩ := Wat.Total.renderModule_exec_total profile_ind
  rw [syntax_ind] at hx
  cases hx
  simp [canonicalReadback?, syntax_ind, ht, hlex, parseSupported_ind]

/-! ## Index scope -/

/-- The syntax-only case is **not** in scope: table index 0 names no table. -/
theorem indirectModule_not_inScope : ¬ IndirectIndicesInScope indirectModule := by
  intro h
  have hf : (⟨ty0, [], indirectBody (.callIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩ : Func) ∈
      indirectModule.funcs := List.mem_cons_self
  have hi : Instr.callIndirect ⟨⟨0, by decide⟩⟩ ty0 ∈
      (⟨ty0, [], indirectBody (.callIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩ : Func).body := by
    simp [indirectBody]
  have := ((h _ hf _ hi).1 _ _ rfl).1
  simp [indirectModule] at this

/-! ## The in-scope case: a real table, read back through the fallback -/

theorem type0_funcTypeAt_table : FuncTypeAt tableModule ty0 :=
  ⟨true, [], { params := [i32T], results := [i32T] }, rfl⟩

theorem tableModule_inScope : IndirectIndicesInScope tableModule := by
  intro f hf i hi
  simp only [tableModule, indirectModule, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    change _ ∈ [_, _, _] at hi <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl | rfl <;>
    refine ⟨fun t y h => ?_, fun t y h => ?_⟩ <;> cases h <;>
    exact ⟨by decide, type0_funcTypeAt_table⟩

theorem syntax_table : moduleSyntax? tableModule = some tableTree := by
  decide +kernel

/-- A `table` field makes `parseFields?` fail under any policy: it has no `table` case. -/
theorem parseFields_cons_table_none {p : CanonicalPolicy} {y : Text.SExp} {ys : List Text.SExp}
    (hy : ∃ zs, toList? y = some (.atom (.sym "table") :: zs)) :
    parseFields? (y :: ys) p = none := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  cases parseFields? ys p with
  | none => rfl
  | some m => simp [hz]

/-- The canonical parser rejects `tableTree` under every policy. -/
theorem parseCanonical_table_policy (p : CanonicalPolicy) :
    parseCanonicalWith? p tableTree = none := by
  have ht : parseFields? (tableField :: tableRest) p = none :=
    parseFields_cons_table_none ⟨_, by unfold tableField; rw [toList?_listOf]⟩
  have hf : parseFields? (indirectType :: tableField :: tableRest) p = none := by
    simp only [parseFields?, Option.bind_eq_bind] at ht ⊢
    rw [ht]
    rfl
  unfold parseCanonicalWith? parseModule?
  rw [tableTree, toList?_listOf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [toList?_listOf]
  simp only [K, kw, Option.bind_some]
  rw [hf]
  rfl

/-- `parseSupported?` reads `tableTree` back exactly, through the fallback. -/
theorem parseSupported_table : parseSupported? tableTree = some tableModule := by
  unfold parseSupported?
  rw [parseCanonical_table_policy]
  rfl

theorem profile_table : WatProfile tableModule := by
  refine ⟨?_, by simp [tableModule, indirectModule], by simp [tableModule, indirectModule],
    by simp [tableModule, indirectModule], ?_, ?_, by simp [tableModule, indirectModule],
    by simp [tableModule, indirectModule], by simp [tableModule, indirectModule]⟩
  · intro rt hrt
    simp only [tableModule, indirectModule, List.mem_cons, List.not_mem_nil, or_false] at hrt
    subst hrt
    refine ⟨by simp [U32Len], fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact ⟨by simp [U32Len], by simp [U32Len], by simp [U32Len]⟩
  · intro t ht
    simp only [tableModule, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact .inl rfl
  · intro f hf
    simp only [tableModule, indirectModule, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      refine ⟨type0_funcTypeAt_table, by simp [U32Len], fun i hi => ?_⟩ <;>
      change _ ∈ [_, _, _] at hi <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
      rcases hi with rfl | rfl | rfl
    · exact .leaf (.intConst _ _)
    · exact .leaf (.localGet _)
    · exact .callIndirect _ type0_funcTypeAt_table
    · exact .leaf (.intConst _ _)
    · exact .leaf (.localGet _)
    · exact .returnCallIndirect _ type0_funcTypeAt_table

/-- **Exact read-back of the in-scope case** through canonical Core WAT (fallback path).
The text is the existential one from `renderModule_exec_total`; no theorem fixes the string. -/
theorem canonicalReadback_table : canonicalReadback? tableModule = some tableModule := by
  obtain ⟨x, text, hx, ht, hlex⟩ := Wat.Total.renderModule_exec_total profile_table
  rw [syntax_table] at hx
  cases hx
  simp [canonicalReadback?, syntax_table, ht, hlex, parseSupported_table]

end Witness

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
