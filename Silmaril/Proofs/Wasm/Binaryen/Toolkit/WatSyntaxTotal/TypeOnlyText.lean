module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnlyBridge

@[expose] public section

/-! # Text read-back of singleton numeric function type modules

`NumericTypeOnly` modules satisfy `WatProfile` (only the `u32` length bounds are used), so the
canonical renderer and the executable lexer succeed on them (`renderModule_exec_total`). With
the syntax-tree read-back of `TypeOnlyBridge`, the executable path
`canonicalReadback?` — build the tree, render it to WAT text, lex the text, run
`Wat.parseSupported?` — returns exactly the original module.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding.Wat

theorem numericTypeOnly_profile {m : Wasm.Module} (h : NumericTypeOnly m) : WatProfile m := by
  obtain ⟨ps, rs, -, -, hpl, hrl, rfl⟩ := h
  refine ⟨?_, by simp [typeOnlyModule], by simp [typeOnlyModule], by simp [typeOnlyModule],
    by simp [typeOnlyModule], by simp [typeOnlyModule], by simp [typeOnlyModule],
    by simp [typeOnlyModule], by simp [typeOnlyModule]⟩
  intro rt hrt
  simp only [typeOnlyModule, List.mem_singleton] at hrt
  subst hrt
  refine ⟨by simp [numericType, U32Len], fun st hst => ?_⟩
  simp only [numericType, List.mem_singleton] at hst
  subst hst
  exact ⟨by simp [U32Len], hpl, hrl⟩

/-- Existence of executable read-back, from renderer totality and parser completeness. -/
theorem numericTypeOnly_canonicalReadback_exists {m : Wasm.Module} (h : NumericTypeOnly m) :
    ∃ m', canonicalReadback? m = some m' := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total (numericTypeOnly_profile h)
  obtain ⟨m', hp⟩ := numericTypeOnly_parserComplete h hx
  exact ⟨m', by simp [canonicalReadback?, hx, ht, hlex, hp]⟩

/-- **Executable round trip.** Read-back exists, and by `canonicalReadback?_eq` it is the
source module. -/
theorem numericTypeOnly_canonicalReadback {m : Wasm.Module} (h : NumericTypeOnly m) :
    canonicalReadback? m = some m := by
  obtain ⟨m', hm⟩ := numericTypeOnly_canonicalReadback_exists h
  rwa [canonicalReadback?_eq hm] at hm

/-- The same round trip with each executable stage named: the canonical tree, the rendered WAT
text, the lexer's exact reproduction of the tree, and the supported parser's result. -/
theorem numericTypeOnly_text_roundtrip {m : Wasm.Module} (h : NumericTypeOnly m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total (numericTypeOnly_profile h)
  have hc := numericTypeOnly_canonicalReadback h
  simp only [canonicalReadback?, hx, ht, hlex, Option.bind_eq_bind, Option.bind_some] at hc
  exact ⟨x, text, hx, ht, hlex, hc⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
