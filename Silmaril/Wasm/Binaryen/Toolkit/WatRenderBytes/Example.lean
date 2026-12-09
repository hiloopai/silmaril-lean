module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Defs

/-! # Byte-escaped rendering: a witness outside the printable profile

`rawTree` is `(data "…")` whose payload is the bytes `ff fe 00 22 5c 41`: not printable, and
not valid UTF-8 (`ff` never occurs in UTF-8). Its string atom is outside `WatAtomOK`
(`raw_not_watAtomOK`), so the printable-only completeness does not apply. It is a
`WatByteDocument` (`raw_byteDocument`), so `raw_complete`, an instance of
`renderWatDocument?_complete_bytes`, gives a rendered text that `sexpWatFullExec?` reads back as
exactly `rawTree`, bytes included.

The `#guard`s are executable checks, not theorems: they pin the rendered text, and that the
payload is not valid UTF-8.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytesExample

open Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Binaryen.Toolkit

def rawBytes : List UInt8 := [0xff, 0xfe, 0x00, 0x22, 0x5c, 0x41]

def rawField : SExp := listOf [.atom (.sym "data"), .atom (.str rawBytes)]

def rawTree : SExp := doc [rawField]

theorem raw_not_watAtomOK : ¬ WatAtomOK (.str rawBytes) := by
  simp only [WatAtomOK, not_and]
  intro h
  exact absurd (h 0xff (by simp [rawBytes])) (by decide)

theorem raw_byteDocument : WatByteDocument rawTree := by
  refine ⟨[rawField], rfl, fun x hx => ?_⟩
  simp only [List.mem_singleton] at hx
  subst hx
  refine .list (fun y hy => ?_) (fun t ht => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact .atom (show WatByteAtomOK (.sym "data") from ⟨by decide, by decide, by decide⟩)
    · exact .atom (by simp [WatByteAtomOK, rawBytes])
  · simp only [List.head?_cons, Option.some.injEq, SExp2.atom.injEq, Atom.sym.injEq] at ht
    subst ht
    decide

/-- **Exact read-back of a non-printable, non-UTF-8 payload**, by the production renderer. -/
theorem raw_complete :
    ∃ text, renderWatDocument? rawTree = some text ∧ sexpWatFullExec? .core3 text = some rawTree :=
  renderWatDocument?_complete_bytes raw_byteDocument

#guard renderWatDocument? rawTree == some "(data \"\\ff\\fe\\00\\22\\5cA\")"
#guard (String.fromUTF8? ⟨rawBytes.toArray⟩).isNone

end Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytesExample
