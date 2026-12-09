module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Parser dispatcher and section accumulation

These lemmas isolate the structural part of canonical parser completeness. Production inverses
remain hypotheses, so this module does not claim parser completeness for a module profile.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding

theorem parseFields?_nil : parseFields? [] = some ({} : Wasm.Module) := rfl

theorem parseFields?_single_type {x : SExp} {rt : RecType}
    (hx : ∃ xs, toList? x = some (.atom (.sym "type") :: xs))
    (ht : parseType? x = some rt) :
    parseFields? [x] = some { types := [rt] } := by
  simp only [parseFields?, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨xs, hx⟩ := hx
  rw [hx, ht]
  rfl

theorem parseFields?_single_function {x : SExp} {f : Func}
    (hx : ∃ xs, toList? x = some (.atom (.sym "func") :: xs))
    (hf : parseFunction? x = some f) :
    parseFields? [x] = some { funcs := [f] } := by
  simp only [parseFields?, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨xs, hx⟩ := hx
  rw [hx, hf]
  rfl

theorem parseFields?_type_function {x y : SExp} {rt : RecType} {f : Func}
    (hx : ∃ xs, toList? x = some (.atom (.sym "type") :: xs))
    (ht : parseType? x = some rt)
    (hy : ∃ ys, toList? y = some (.atom (.sym "func") :: ys))
    (hf : parseFunction? y = some f) :
    parseFields? [x, y] = some { types := [rt], funcs := [f] } := by
  obtain ⟨xs, hx⟩ := hx
  obtain ⟨ys, hy⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind, Option.bind_some]
  rw [hy, hf]
  rw [hx, ht]
  rfl

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
