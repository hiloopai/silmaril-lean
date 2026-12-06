module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Context
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Basic
import Silmaril.Cli.Text.Thms

@[expose] public section

/-! # Canonical i32 memory-field parser inverse -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Formats.SExpEncoding.Wat

theorem memory_inverse {m : MemoryType} (ha : m.address = .i32) :
    ∃ x, memorySyntax? m = some x ∧ parseMemory? x = some m := by
  cases m with
  | mk address limits =>
    cases address with
    | i32 =>
      cases limits with
      | mk min maxOpt =>
       cases hm : maxOpt with
      | none =>
        let x := L (K "memory" :: [K (toString min.val)])
        have hu : unsignedSyntax? 64 min.val =
            some (K (toString min.val)) :=
          unsignedSyntax?_ok min.isLt
        refine ⟨x, ?_, ?_⟩
        · simp [x, memorySyntax?, memoryTypeSyntax?, memoryLimitsSyntax?, hu]
        · have hx : toList? x = some [K "memory", K (toString min.val)] := by
            change toList? (listOf [K "memory", K (toString min.val)]) = _
            rw [toList?_listOf]
          unfold parseMemory?
          rw [hx]
          change ((toString min.val).toNat? >>= fun min' =>
            (if h : min' < 2 ^ 64 then
              some ⟨.i32, ⟨⟨min', h⟩, none⟩⟩ else none)) =
            some (⟨.i32, ⟨min, none⟩⟩ : MemoryType)
          rw [Silmaril.Cli.Text.toNat?_toString]
          simp
       | some max =>
        let x := L (K "memory" :: [K (toString min.val), K (toString max.val)])
        have hu₁ : unsignedSyntax? 64 min.val =
            some (K (toString min.val)) :=
          unsignedSyntax?_ok min.isLt
        have hu₂ : unsignedSyntax? 64 max.val = some (K (toString max.val)) :=
          unsignedSyntax?_ok max.isLt
        refine ⟨x, ?_, ?_⟩
        · simp [x, memorySyntax?, memoryTypeSyntax?, memoryLimitsSyntax?, hu₁, hu₂]
        · have hx : toList? x = some
            [K "memory", K (toString min.val), K (toString max.val)] := by
            change toList? (listOf
              [K "memory", K (toString min.val), K (toString max.val)]) = _
            rw [toList?_listOf]
          unfold parseMemory?
          rw [hx]
          change ((toString min.val).toNat? >>= fun min' =>
            (toString max.val).toNat? >>= fun max' =>
            (if h : min' < 2 ^ 64 ∧ max' < 2 ^ 64 then
              some ⟨.i32, ⟨⟨min', h.1⟩, some ⟨max', h.2⟩⟩⟩ else none)) =
            some (⟨.i32, ⟨min, some max⟩⟩ : MemoryType)
          rw [Silmaril.Cli.Text.toNat?_toString, Silmaril.Cli.Text.toNat?_toString]
          simp
    | i64 =>
      cases ha

theorem parseFields?_single_memory {x : Text.SExp} {m : MemoryType}
    (hx : ∃ xs, toList? x = some (.atom (.sym "memory") :: xs))
    (hm : parseMemory? x = some m) :
    parseFields? [x] = some (memoryOnlyModule m) := by
  simp only [parseFields?, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨xs, hx⟩ := hx
  rw [hx, hm]
  rfl

theorem parseMemory_head {x : Text.SExp} {m : MemoryType}
    (h : parseMemory? x = some m) :
    ∃ xs, toList? x = some (.atom (.sym "memory") :: xs) := by
  unfold parseMemory? at h
  cases hx : toList? x with
  | none => simp [hx] at h
  | some xs =>
    cases xs with
    | nil => simp [hx] at h
    | cons head tail =>
      cases head with
      | nil => simp [hx] at h
      | atom a =>
        cases a with
        | sym s =>
          by_cases hs : s = "memory"
          · subst hs
            exact ⟨tail, by simp⟩
          · simp [hx, hs] at h
        | str bytes => simp [hx] at h
        | id name => simp [hx] at h
      | cons head tail => simp [hx] at h

theorem memoryOnlyModule_context_ok (m : MemoryType) :
    (moduleContextAll (memoryOnlyModule m)).Ok :=
  (anon_moduleContextAll (memoryOnlyModule m)).ok

theorem memoryOnlyModule_syntax_of {m : MemoryType} {x : Text.SExp}
    (hc : (moduleContextAll (memoryOnlyModule m)).Ok)
    (hs : memorySyntax? m = some x) :
    moduleSyntax? (memoryOnlyModule m) =
      some (doc [L (K "module" :: [x])]) := by
  have hc2 : (moduleContextAll { memories := [m] }).Ok := by
    simpa only [memoryOnlyModule] using hc
  simp [moduleSyntax?, memoryOnlyModule, hs, hc2]

theorem parseModule_memoryOnly_of {m : MemoryType} {x : Text.SExp}
    (hp : parseMemory? x = some m) :
    parseModule? (doc [L (K "module" :: [x])]) = some (memoryOnlyModule m) := by
  have hf : parseFields? [x] = some (memoryOnlyModule m) :=
    parseFields?_single_memory (by exact parseMemory_head hp) hp
  exact parseModule_fields hf

theorem memoryOnly_syntax_readback {m : MemoryType} (ha : m.address = .i32) :
    ∃ x, moduleSyntax? (memoryOnlyModule m) = some x ∧
      parseSupported? x = some (memoryOnlyModule m) := by
  obtain ⟨x, hs, hp⟩ := memory_inverse ha
  have hm := memoryOnlyModule_syntax_of (memoryOnlyModule_context_ok m) hs
  exact ⟨_, hm, parseSupported_of_canonical (parseModule_memoryOnly_of hp) hm⟩

theorem memoryOnly_profile {m : MemoryType} (_ha : m.address = .i32) :
    WatProfile (memoryOnlyModule m) := by
  refine ⟨by simp [memoryOnlyModule], by simp [memoryOnlyModule],
    by simp [memoryOnlyModule], by simp [memoryOnlyModule],
    by simp [memoryOnlyModule], by simp [memoryOnlyModule],
    by simp [memoryOnlyModule], by simp [memoryOnlyModule],
    by simp [memoryOnlyModule]⟩

theorem memoryOnly_text_roundtrip {m : MemoryType} (ha : m.address = .i32) :
    ∃ x text, moduleSyntax? (memoryOnlyModule m) = some x ∧
      renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧
      parseSupported? x = some (memoryOnlyModule m) := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (memoryOnly_profile ha)
  obtain ⟨y, hy, hpy⟩ := memoryOnly_syntax_readback ha
  rw [hx] at hy
  cases hy
  exact ⟨x, text, hx, ht, hlex, hpy⟩

theorem memoryOnly_canonicalReadback {m : MemoryType} (ha : m.address = .i32) :
    canonicalReadback? (memoryOnlyModule m) = some (memoryOnlyModule m) := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := memoryOnly_text_roundtrip ha
  simp [canonicalReadback?, hx, ht, hlex, hp]

def realisticMemory : MemoryType :=
  ⟨.i32, ⟨⟨2 ^ 8, by decide⟩, some ⟨2 ^ 16, by decide⟩⟩⟩

theorem realisticMemory_canonicalReadback :
    canonicalReadback? (memoryOnlyModule realisticMemory) =
      some (memoryOnlyModule realisticMemory) :=
  memoryOnly_canonicalReadback (by rfl)


end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
