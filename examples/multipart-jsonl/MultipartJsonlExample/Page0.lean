module

public import Silmaril.Formats.Multipart.Jsonl.Defs

@[expose] public section
namespace MultipartJsonlExample.Page0

open Silmaril.Formats.Multipart

def page : Jsonl.Page where
  group := ⟨0, ⟨0⟩, 2, ⟨⟨0⟩, 12⟩⟩
  wire := [34, 195, 169, 34, 13, 10, 45, 49, 46, 50, 48, 10]
  records := [⟨⟨0⟩, ⟨⟨0⟩, 5⟩, true, .scalar (some (.string [233]))⟩,
    ⟨⟨1⟩, ⟨⟨6⟩, 5⟩, true, .scalar (some (.number ⟨true, 120, -2⟩))⟩]
  wireSize := rfl
  recordCount := rfl
  decoded := by rfl

end MultipartJsonlExample.Page0
