module

public import Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import all Init.Data.Repr

@[expose] public section

/-! # Kernel proofs for the tables-and-indirect-calls witness

* **Wax's named text**: the production lexer and `parseSupported?` are evaluated by the kernel.
  The canonical parser rejects the tree, and `Source.module?` reads `ciModule`.
* **Canonical tree**: `moduleSyntax? ciModule = some canonTree` is evaluated by the kernel; the
  builder's `toString` on indices needs `import all Init.Data.Repr`. The `call_indirect` builder is
  context-dependent: it needs `functionType? I 0` to succeed in the module's context, and here the
  declared type 0 is the function type `(i32) → i32` (`type0_funcTypeAt`).
* **Canonical parser rejects `canonTree`** (`parseCanonical_canon`): `parseFields?` has no
  `table` case, so the first table field fails whatever the other fields parse to
  (`parseFields_cons_table_none`). No numeral is evaluated.
* **Canonical text**: `WatProfile ciModule` holds (`profile_ci`): tables have the default
  `ref.null` initialiser, the passive segment's item is the constant `ref.func 0`, and each
  `call_indirect`/`return_call_indirect` needs `FuncTypeAt ciModule 0`, stated explicitly.
  `renderModule_exec_total` gives the text and its exact lexical read-back.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.CoreWat.CallIndirect

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect

/-! ## Wax's named text -/

theorem lex_ci :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 ciWat = some ciTree := by
  decide +kernel

theorem parseCanonical_ci : (parseCanonical? ciTree).isNone = true := by
  decide +kernel

theorem parse_ci : parseSupported? ciTree = some ciModule := by
  rfl

/-! ## Canonical tree, rejection and fallback -/

theorem syntax_ci : moduleSyntax? ciModule = some canonTree := by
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

/-- A tail that does not parse makes `parseFields?` fail. -/
theorem parseFields_cons_none {p : CanonicalPolicy} {y : Text.SExp} {ys : List Text.SExp}
    (h : parseFields? ys p = none) : parseFields? (y :: ys) p = none := by
  simp [parseFields?, h]

/-- The canonical parser rejects `canonTree` under **every** policy (no `table` field case). -/
theorem parseCanonical_canon_policy (p : CanonicalPolicy) :
    parseCanonicalWith? p canonTree = none := by
  have ht : parseFields? (canonTable1 :: canonRest) p = none :=
    parseFields_cons_table_none ⟨_, by unfold canonTable1; rw [toList?_listOf]⟩
  have hf : parseFields? (canonType :: canonTable1 :: canonRest) p = none :=
    parseFields_cons_none ht
  unfold parseCanonicalWith? parseModule?
  rw [canonTree, toList?_listOf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [toList?_listOf]
  simp only [K, kw, Option.bind_some]
  rw [hf]
  rfl

/-- Legacy policy (the default). -/
theorem parseCanonical_canon : parseCanonical? canonTree = none :=
  parseCanonical_canon_policy {}

/-- The policy `parseSupported?` uses. -/
theorem parseCanonical_canon_extended : parseCanonicalWith? .extended canonTree = none :=
  parseCanonical_canon_policy .extended

theorem parseCanon_ci : parseSupported? canonTree = some ciModule := by
  unfold parseSupported?
  rw [parseCanonical_canon_extended]
  rfl

/-! ## The context-dependent type use, the profile and the exact round trip -/

/-- Type index 0 names the function type `(i32) → i32` of `ciModule`. -/
theorem type0_funcTypeAt : FuncTypeAt ciModule ty0 :=
  ⟨true, [], { params := [i32T], results := [i32T] }, rfl⟩

theorem profile_ci : WatProfile ciModule := by
  refine ⟨?_, by simp [ciModule], by simp [ciModule], by simp [ciModule], ?_, ?_,
    by simp [ciModule], ?_, ?_⟩
  · intro rt hrt
    simp only [ciModule, List.mem_cons, List.not_mem_nil, or_false] at hrt
    subst hrt
    refine ⟨by simp [U32Len], fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact ⟨by simp [U32Len], by simp [U32Len], by simp [U32Len]⟩
  · intro t ht
    simp only [ciModule, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .inl rfl
  · intro f hf
    simp only [ciModule, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨type0_funcTypeAt, by simp [U32Len], fun i hi => ?_⟩
      change _ ∈ [_] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact .leaf (.localGet _)
    all_goals
      refine ⟨type0_funcTypeAt, by simp [U32Len], fun i hi => ?_⟩
      change _ ∈ [_, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact .leaf (.intConst _ _)
      · exact .leaf (.localGet _)
    · exact .callIndirect _ type0_funcTypeAt
    · exact .callIndirect _ type0_funcTypeAt
    · exact .returnCallIndirect _ type0_funcTypeAt
  · intro e he
    simp only [ciModule, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    refine ⟨by simp [U32Len], fun x hx => ?_, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact .refFunc _
  · intro e he
    simp only [ciModule, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- The canonical text exists and the production lexer reproduces `canonTree` from it. -/
theorem canon_text : ∃ text, renderWatDocument? canonTree = some text ∧
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some canonTree := by
  obtain ⟨x, text, hx, ht, hlex⟩ := Wat.Total.renderModule_exec_total profile_ci
  rw [syntax_ci] at hx
  cases hx
  exact ⟨text, ht, hlex⟩

theorem canonicalReadback_ci : canonicalReadback? ciModule = some ciModule := by
  obtain ⟨text, ht, hlex⟩ := canon_text
  simp [canonicalReadback?, syntax_ci, ht, hlex, parseCanon_ci]

end Silmaril.Proofs.Wasm.Wax.Full.CoreWat.CallIndirect
