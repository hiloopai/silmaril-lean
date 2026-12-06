module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Basic
public import Silmaril.Cli.Text.Thms

@[expose] public section

/-! # Canonical i32 memory-field parser inverse -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

def i32Memory (n : Nat) (hn : n < 2 ^ 64) : MemoryType :=
  ⟨.i32, ⟨⟨n, hn⟩, none⟩⟩

theorem memory_inverse {n : Nat} (hn : n < 2 ^ 64)
    (hc : n ∈ ValuesExamples.unCands 64 (toString n).toList) :
    ∃ x, memorySyntax? (i32Memory n hn) = some x ∧
      parseMemory? x = some (i32Memory n hn) := by
  have hu : unsignedSyntax? 64 n = some (K (toString n)) := by
    have hc' : n ∈ ValuesExamples.unCands 64 (Nat.toDigits 10 n) := by
      rw [← Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.toString_toList]
      exact hc
    simp [unsignedSyntax?, hc']
  let x := L [K "memory", K (toString n)]
  refine ⟨x, ?_, ?_⟩
  · simp [x, memorySyntax?, memoryTypeSyntax?, memoryLimitsSyntax?, i32Memory, hu]
  · have hx : toList? x = some [K "memory", K (toString n)] := by
      change toList? (listOf [K "memory", K (toString n)]) = _
      rw [toList?_listOf]
    unfold parseMemory?
    rw [hx]
    change ((toString n).toNat? >>= fun min =>
      (if h : min < 2 ^ 64 then some (i32Memory min h) else none)) =
      some (i32Memory n hn)
    rw [Silmaril.Cli.Text.toNat?_toString]
    simp [i32Memory]
    exact hn

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
