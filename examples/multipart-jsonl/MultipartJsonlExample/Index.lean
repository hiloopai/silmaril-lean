module

public import Silmaril.Formats.Multipart.Defs

@[expose] public section
namespace MultipartJsonlExample

open Silmaril.Formats.Multipart

def manifest : Manifest where
  schema := schemaV1
  root := `MultipartJsonlExample
  format := ⟨"jsonl", 1⟩
  parser := ⟨"jsonwire.rfc8259.lf", 1⟩
  source := ⟨"examples/multipart-jsonl/source.jsonl", 21,
    some ⟨"sha256", "cbe54ee665ccae23044f0e4a32fedea280f317421db7e9bee624741082c89d0e"⟩⟩
  limits := ⟨2, 12⟩
  groups := [⟨⟨0, ⟨0⟩, 2, ⟨⟨0⟩, 12⟩⟩, `MultipartJsonlExample.Page0⟩,
    ⟨⟨1, ⟨2⟩, 2, ⟨⟨12⟩, 9⟩⟩, `MultipartJsonlExample.Page1⟩]

end MultipartJsonlExample
